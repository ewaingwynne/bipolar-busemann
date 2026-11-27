#!/usr/bin/env python3
"""Build the manifest_add.py SPEC for the M2 freeze from the approved probe, DEPS.txt and SPEC.json.

Usage: python3 -I tools/packet/make_manifest_spec.py PROBE.lean DEPS.txt SPEC.json OUT.json
Dependencies are exactly those used by tools/freeze_from_probe.py (kernel-term deps + textual deps)."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import freeze_from_probe as ff  # noqa: E402

NS = "BipolarBusemann"
probe, deps, spec = (Path(a) for a in sys.argv[1:4])
out = Path(sys.argv[4])
sp = json.loads(spec.read_text(encoding="utf-8"))
names = [d["name"] for d in sp["decls"]]
order = {n: k for k, n in enumerate(names)}
blocks = ff.blocks(probe.read_text(encoding="utf-8"))
direct = ff.owners(deps, names)
for n in names:
    direct[n] |= ff.textual_deps(blocks[n], names, n, order)
kind = {d["name"]: d["kind"] for d in sp["decls"]}
path = {d["name"]: d["file"].replace(".", "/") + ".lean" for d in sp["decls"]}


def closure(n):
    seen, stack = set(), list(direct[n])
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        stack.extend(direct[u])
    return sorted(path[u] for u in seen if kind[u] == "definition")


loc, missing = {}, []
for n in names:
    m = re.search(r"paper\.txt:L\d+(?:-\d+)?", blocks[n])
    loc[n] = m.group(0) if m else None
    if not m:
        missing.append(n)
print("declarations without a paper.txt locator:", missing)
# docstrings without a locator: nearest correct locator (reported to the orchestrator)
FALLBACK: dict[str, str] = {
    "Weights.massRep": "paper.txt:L197-203",    # normalizing constant of the Boltzmann weights (as Weights.massMn)
    "ballOfSub": "paper.txt:L847-876",          # Definition 2.9 (as KSub)
    "qGeodFrom": "paper.txt:L1586-1593",        # Definition 3.5 (as IsQMostGeodesic)
    "planeEdgeTime": "paper.txt:L847-856",      # Definition 2.9 (edges compared through their times; as stage)
}
for n, r in FALLBACK.items():
    if not loc.get(n):
        loc[n] = r
still = [n for n in names if not loc.get(n)]
if still:
    raise SystemExit(f"no source locator: {still}")
ref = ("review/approvals/M1-M2.md (probe sha256 ca0e162d39f40dbbfa330f5fc5dff9722a4a181de9f0414f106d688626569a8f); "
       "review/audits/AU-M1-anchors.md; review/audits/AU-M1-defs.md; ERRATA.md R4")
items = []
for d in sp["decls"]:
    n, k = d["name"], d["kind"]
    it = {"id": f"{'thm' if k == 'theorem' else 'def'}.{n}.v1", "kind": k, "export": f"{NS}.{n}",
          "path": path[n], "source_range": loc[n], "contract_id": f"paper.{n}", "approved_at": "2026-11-26",
          "approval_ref": ref, "ruling_ref": "ERRATA.md R1–R4, AUTO-1…AUTO-14", "closure": closure(n)}
    if k == "theorem":
        it["implementation"] = {"module": d["file"].replace(".Frozen.", ".Internal."),
                                "export": f"{NS}.Internal.{n}"}
    items.append(it)
out.write_text(json.dumps(items, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
print(len(items), "items;", sum(1 for i in items if i["kind"] == "theorem"), "theorems; max closure",
      max(len(i["closure"]) for i in items))
