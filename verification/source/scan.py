"""Supplemental text check. The kernel and proof-body audit are authoritative."""
import re
import subprocess
from pathlib import Path

forbidden = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by|extern|native_decide|ofReduceNat|ofReduceBool|skipKernelTC)\b|^\s*(?:private\s+|public\s+)?partial\s+def\b", re.M)
tokens = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"|[^\-"/]+|.')
files = subprocess.check_output(["git", "ls-files", "-z", "*.lean"]).decode().strip("\0").split("\0")
hits = []
for fn in files:
    depth = 0
    for i, line in enumerate(Path(fn).read_text().splitlines(), 1):
        code = ""
        for tok in tokens.findall(line):
            if tok == "/-":
                depth += 1
            elif depth:
                if tok == "-/":
                    depth -= 1
            elif tok == "--":
                break
            elif not tok.startswith('"'):
                code += tok
        if forbidden.search(code):
            hits.append(f"{fn}:{i} {code.strip()}")
    if depth:
        raise ValueError(f"{fn}: unterminated comment")
print(f"Tracked Lean files: {len(files)}")
print("Matching code lines:", len(hits))
for line in hits:
    print(line)
if hits:
    raise SystemExit(1)
