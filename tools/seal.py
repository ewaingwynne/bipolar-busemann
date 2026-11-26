#!/usr/bin/env python3
"""Seal DRAFT_SORRY theorem anchors with their registered provider (orchestrator only).

Usage: python3 -I tools/seal.py ANCHOR_ID[=ARGS] [ANCHOR_ID[=ARGS] ...]

For each anchor: replaces the exact body `by sorry` between FROZEN_ANCHOR_PROOF_BEGIN/END with
`by exact <implementation.export> ARGS` (ARGS = the anchor's own explicit binder names, space separated,
e.g. `thm.foo.v1=θ hθ`; empty when the anchor has no binders before the colon) and sets the manifest
state to SEALED. Prefix/suffix hashes are
unchanged by construction (checked). Run tools/check.sh afterwards.
"""
import hashlib, json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
MAN = ROOT / "frozen-anchor-manifest.json"
data = json.loads(MAN.read_text(encoding="utf-8"))
for arg in sys.argv[1:]:
    aid, _, args = arg.partition("=")
    if any(not tok.replace("_", "").replace("'", "").isidentifier() and not tok.isalnum() for tok in args.split()):
        raise SystemExit(f"{aid}: ARGS must be binder names only")
    a = next(x for x in data["anchors"] if x["id"] == aid)
    if a["kind"] != "theorem" or a["state"] != "DRAFT_SORRY":
        raise SystemExit(f"{aid}: not a DRAFT_SORRY theorem")
    p = ROOT / a["path"]
    t = p.read_text(encoding="utf-8")
    old = "-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n-- FROZEN_ANCHOR_PROOF_END\n"
    if t.count(old) != 1:
        raise SystemExit(f"{aid}: unexpected proof region")
    t2 = t.replace(old, f"-- FROZEN_ANCHOR_PROOF_BEGIN\n  by exact {a['implementation']['export']}{(' ' + args) if args else ''}\n-- FROZEN_ANCHOR_PROOF_END\n")
    bs = t2.index("\n", t2.index("FROZEN_ANCHOR_PROOF_BEGIN")) + 1
    be = t2.rfind("\n", 0, t2.index("FROZEN_ANCHOR_PROOF_END")) + 1
    h = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
    if (h(t2[:bs]), h(t2[be:])) != (a["prefix_sha256"], a["suffix_sha256"]):
        raise SystemExit(f"{aid}: prefix/suffix hash mismatch")
    p.write_text(t2, encoding="utf-8")
    a["state"] = "SEALED"
    print("sealed", aid, "->", a["implementation"]["export"])
MAN.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
