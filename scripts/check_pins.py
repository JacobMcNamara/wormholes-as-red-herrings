"""Check the Lean version and Lake's Git checkouts against the project pins."""

import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(directory, *args):
    return subprocess.check_output(args, cwd=directory, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def manifest(directory):
    data = json.loads((directory / "lake-manifest.json").read_text())
    entries = {p["name"]: p for p in data["packages"]}
    require(len(entries) == len(data["packages"]), f"{directory}: duplicate package")
    return entries


def check(root):
    pin = (root / "lean-toolchain").read_text().strip()
    version = run(root, "lean", "--version")
    require(pin.startswith("leanprover/lean4:v") and
            version.startswith(f"Lean (version {pin.split(':v')[1]},"),
            f"{version} does not match {pin}")
    print(version)

    packages = manifest(root)
    direct = {r["name"]: r for r in tomllib.loads((root / "lakefile.toml").read_text())["require"]}
    require(direct.keys() == {n for n, p in packages.items() if not p["inherited"]},
            "direct dependencies disagree with lakefile.toml")
    for name, p in sorted(packages.items()):
        path = root / ".lake" / "packages" / name
        require(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"]),
                f"{name}: expected a pinned Git commit")
        if name in direct:
            require((p["url"], p["rev"]) == (direct[name]["git"], direct[name]["rev"]),
                    f"{name}: specification disagrees with lakefile.toml")
        require((path / ".git").exists(), f"{name}: no checkout at {path}")
        require(run(path, "git", "rev-parse", "HEAD") == p["rev"],
                f"{name}: HEAD disagrees with the manifest")
        require(not run(path, "git", "status", "--porcelain", "--untracked-files=normal"),
                f"{name}: modified checkout")
        print(name, p["rev"])

    # Both direct dependencies carry their own manifests. Check the diamond,
    # including every transitive pin shared by the two libraries.
    for name in direct:
        for dep, p in manifest(root / ".lake" / "packages" / name).items():
            require(dep in packages and p["rev"] == packages[dep]["rev"],
                    f"{dep}: pin disagrees with {name}'s manifest")


if __name__ == "__main__":
    try:
        check(ROOT)
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Dependency check failed: {error}")
