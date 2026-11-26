#!/usr/bin/env python3
"""List unresolved DEPS/ROUTES/EDGE targets and coverage targets across graph/packets/*.md (orchestrator only)."""
import re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
nodes, refs, cov = {}, [], []
for p in sorted((ROOT / "graph/packets").glob("*.md")):
    t = p.read_text(encoding="utf-8")
    for m in re.finditer(r"(?m)^NODE:\s*(\S+)", t):
        nodes.setdefault(m.group(1), p.name)
    cur = None
    for line in t.splitlines():
        m = re.match(r"^NODE:\s*(\S+)", line)
        if m: cur = m.group(1); continue
        m = re.match(r"^(DEPS|ROUTES):\s*(.*)$", line)
        if m and cur and m.group(2).strip() not in ("-", ""):
            for x in re.split(r"[,\s]+", m.group(2).strip()):
                if x: refs.append((p.name, cur, x))
        m = re.match(r"^DISPOSITION:\s*NODE\s+(.*)$", line)
        if m:
            for x in re.split(r"[,\s]+", m.group(1).strip()):
                if x: cov.append((p.name, x))
missing = sorted({(x, src, n) for src, n, x in refs if x not in nodes})
cmiss = sorted({(x, src) for src, x in cov if x not in nodes})
print(f"{len(nodes)} nodes; {len(refs)} dependency refs; {len(missing)} unresolved; {len(cmiss)} unresolved coverage targets")
for x, src, n in missing: print(f"  DEP {x}  (from {n} in {src})")
for x, src in cmiss: print(f"  COV {x}  (in {src})")
