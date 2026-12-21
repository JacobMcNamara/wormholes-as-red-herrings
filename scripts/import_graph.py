"""Check Lean import boundaries and query the local graph without building Lean."""

import argparse
from collections import Counter, deque
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CHECKS = {"AxiomAudit", "SetupCheck", "Examples"}


def imports(path):
    """Read the project's one-import-per-line headers, ignoring nested comments."""
    depth = 0
    with path.open(encoding="utf-8") as src:
        for raw in src:
            line = ""
            for token in re.split(r"(/-|-/|--)", raw):
                if token == "/-":
                    depth += 1
                elif token == "-/":
                    depth -= 1
                elif not depth:
                    if token == "--":
                        break
                    line += token
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(\S+)", line)
            if not match:
                if re.search(r"\bimport\b", line):
                    raise SystemExit(f"Unsupported import syntax in {path}: {line}")
                break
            yield match[1]


def root(name):
    return name.partition(".")[0]


def read_graph():
    paths = sorted([*ROOT.glob("*.lean"), *ROOT.glob("[!.]*/**/*.lean")])
    files = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in paths}
    roots = {root(m) for m in files}
    graph = {}
    for module, path in files.items():
        deps = [d for d in imports(path) if root(d) in roots]
        for d, count in Counter(deps).items():
            if d not in files:
                raise SystemExit(f"{module} imports missing {d}")
            if count > 1:
                raise SystemExit(f"{module} imports {d} more than once")
        graph[module] = deps
    if not {"Wormholes", "AxiomAudit"} <= graph.keys():
        raise SystemExit("Missing Wormholes.lean or AxiomAudit.lean")
    return graph


def paths_from(graph, start):
    """Return one shortest-path predecessor per reachable module, including start."""
    parents = {start: None}
    queue = deque([start])
    while queue:
        module = queue.popleft()
        for d in graph[module]:
            if d not in parents:
                parents[d] = module
                queue.append(d)
    return parents


def check(graph):
    layers = {root(m): set() for m in graph}
    for m, deps in graph.items():
        layer = root(m)
        if layer == "Examples" and m != "Examples" and len(deps) != 1:
            raise SystemExit(f"{m} must import exactly one local library module")
        for d in deps:
            if root(d) in CHECKS and not (m == "Examples" and root(d) == "Examples"):
                raise SystemExit(f"{m} imports a check or example: {d}")
            if root(d) == "Wormholes" and layer not in {"Wormholes", "AxiomAudit"}:
                raise SystemExit(f"{m} depends on the application: {d}")
            if layer != root(d):
                layers[layer].add(root(d))
    for name, edges in [("module", graph), ("library", layers)]:
        try:
            TopologicalSorter(edges).prepare()
        except CycleError as e:
            raise SystemExit(f"{name} cycle: {' -> '.join(reversed(e.args[1]))}") from e

    reached = paths_from(graph, "Wormholes").keys()
    outside = {m for m in graph if root(m) == "Wormholes"} - reached
    if outside:
        raise SystemExit(f"Missing from Wormholes and its audit: {sorted(outside)}")
    audited = paths_from(graph, "AxiomAudit")
    if "Wormholes" not in audited:
        raise SystemExit("AxiomAudit does not import Wormholes")
    # Every production component has a route through its public entry point.
    # A tree of examples is useful only if each library is tried in isolation.
    libraries = {m for m in graph if root(m) == m} - CHECKS - {"Wormholes"}
    for name in sorted(libraries):
        direct = graph.get("Examples." + name)
        if direct != [name]:
            raise SystemExit(f"Examples.{name} must import just the {name} entry point")
        members = {m for m in graph if root(m) == name}
        lost = members - paths_from(graph, name).keys()
        if lost:
            raise SystemExit(f"Missing from {name} entry point: {sorted(lost)}")
        if name not in graph["AxiomAudit"]:
            raise SystemExit(f"AxiomAudit does not import {name}")
        if not members.intersection(reached):
            raise SystemExit(f"Wormholes uses no module of {name}")
    indirect = {m for m in reached if m.startswith("Wormholes.")} - set(graph["Wormholes"])
    if indirect:
        raise SystemExit(f"Missing direct imports in Wormholes.lean: {sorted(indirect)}")
    return layers, reached


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="print all direct local imports")
    mode.add_argument("--module", help="show imports and reverse dependencies")
    mode.add_argument("--path", nargs=2, metavar=("FROM", "TO"), help="show one shortest import path")
    args = parser.parse_args()
    graph = read_graph()
    layers, reached = check(graph)
    for m in args.path or ([args.module] if args.module else []):
        if m not in graph:
            parser.error(f"unknown module {m}")
    if args.json:
        print(json.dumps(graph, indent=2))
    elif args.path:
        start, target = args.path
        parents = paths_from(graph, start)
        if target not in parents:
            raise SystemExit(f"No local import path from {start} to {target}")
        path = [target]
        while path[-1] != start:
            path.append(parents[path[-1]])
        print(" -> ".join(reversed(path)))
    elif args.module:
        m = args.module
        reverse = {n: [] for n in graph}
        for n, deps in graph.items():
            for d in deps:
                reverse[d].append(n)
        for name, edges in [("Imports", graph), ("Imported by", reverse)]:
            print(f"{name} ({len(edges[m])} direct, {len(paths_from(edges, m)) - 1} total)")
            for d in edges[m]:
                print(f"  {d}")
    else:
        counts = Counter(map(root, graph))
        print("Root | modules | reached from Wormholes | imports from other local roots")
        for layer in sorted(layers):
            used = sum(root(m) == layer for m in reached)
            print(f"{layer} | {counts[layer]} | {used} | {', '.join(sorted(layers[layer])) or '—'}")
        components = reached - {"Wormholes"}
        print(f"{len(components)} dependencies of Wormholes, "
              f"{sum(len(graph[m]) for m in components)} direct imports among them")


if __name__ == "__main__":
    main()
