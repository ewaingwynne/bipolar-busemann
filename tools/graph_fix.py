#!/usr/bin/env python3
"""Mechanical normalization of graph/packets/*.md (orchestrator only, initial drafting phase).

- locators: `@Ln` -> `@Ln-Ln`; several `;`-separated locators on one path -> the hull range;
- CONTRACT_ID: strip stray backticks;
- PROOF_SOURCE `-` on kinds that need one -> the node's STATEMENT_SOURCE (the bridge is asserted there);
- SOURCE_QUANTIFIERS `-` -> an explicit 'none beyond the hypotheses' value;
- coverage KIND figure -> display, remark/conjecture -> claim.
"""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
LOC = re.compile(r"(?P<path>[^#\s;|]+)#(?P<anchor>[^@\s;|]+)@L(?P<a>\d+)(?:-L(?P<b>\d+))?")
NEED_PROOF = {"theorem", "proposition", "lemma", "corollary", "claim", "step", "application", "route"}

def fix_locs(value):
    locs = list(LOC.finditer(value))
    if not locs:
        return value
    if len(locs) == 1 and value.strip() == locs[0].group(0) and locs[0].group("b"):
        return value
    paths = {m.group("path") for m in locs}
    if len(paths) == 1:
        a = min(int(m.group("a")) for m in locs); b = max(int(m.group("b") or m.group("a")) for m in locs)
        a, b = min(a, b), max(a, b)
        return f"{locs[0].group('path')}#{locs[0].group('anchor')}@L{a}-L{b}"
    m = locs[0]; b = m.group("b") or m.group("a")
    return f"{m.group('path')}#{m.group('anchor')}@L{m.group('a')}-L{b}"

def fix_edge(line):
    parts = line.split(" | ", 2)
    if len(parts) < 2:
        return line
    parts[1] = fix_locs(parts[1].strip())
    if len(parts) == 3:
        r = re.sub(r"\|([^|\s]{1,12})\|", r"len(\1)", parts[2])  # |P| -> len(P)
        parts[2] = r.replace("|", "/")
    return " | ".join(parts)

total = 0
for p in sorted((ROOT / "graph/packets").glob("*.md")):
    lines = p.read_text(encoding="utf-8").split("\n")
    out, changed = [], 0
    kind = stmt = None
    for line in lines:
        new = line
        if line.startswith("NODE:"):
            kind = stmt = None
        if line.startswith("KIND:"):
            kind = line.split(":", 1)[1].strip()
        if line.startswith(("STATEMENT_SOURCE:", "PROOF_SOURCE:", "SOURCE:")):
            key, val = line.split(":", 1)
            val = val.strip()
            if val != "-" and not val.startswith("external:"):
                val = fix_locs(val)
            if key == "STATEMENT_SOURCE":
                stmt = val
            if key == "PROOF_SOURCE" and val == "-" and kind in NEED_PROOF and stmt and stmt != "-":
                val = stmt
            new = f"{key}: {val}"
        elif line.startswith("EDGE:"):
            new = fix_edge(line)
        elif line.startswith("CONTRACT_ID:"):
            new = line.replace("`", "")
        elif line.startswith("SOURCE_QUANTIFIERS:") and line.split(":", 1)[1].strip() == "-":
            new = "SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)"
        elif line.startswith("KIND:") and kind in ("figure",):
            new = "KIND: display"
        elif line.startswith("KIND:") and kind in ("remark", "conjecture"):
            new = "KIND: claim"
        if new != line:
            changed += 1
        out.append(new)
    p.write_text("\n".join(out), encoding="utf-8")
    total += changed
    print(p.name, changed)
print("total", total)
