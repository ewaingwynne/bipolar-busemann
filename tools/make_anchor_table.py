#!/usr/bin/env python3
"""Generate graph/anchor-table.md (frozen anchors used as graph nodes) from frozen-anchor-manifest.json.

Usage: python3 -I tools/make_anchor_table.py   (orchestrator only)

Theorem anchors are the graph roots; a selection of source-facing definition anchors are `KIND: definition` graph nodes
(ID `def:<Lean name>`). Each row gives the identity fields extractors copy verbatim and the owning slice.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NS = "BipolarBusemann."

# Lean theorem name -> (graph node id, owning slice, source item)
THEOREMS = {
    "thm_1_6": ("thm:1.6", "A", "Thm 1.6 (+ S-a measurable version, AUTO-8)"),
    "thm_1_7_i": ("thm:1.7.i", "A", "Thm 1.7(i)"), "thm_1_7_ii": ("thm:1.7.ii", "A", "Thm 1.7(ii)"),
    "thm_1_7_iii": ("thm:1.7.iii", "A", "Thm 1.7(iii)"), "thm_1_7_iv": ("thm:1.7.iv", "A", "Thm 1.7(iv)"),
    "prop_1_8_exists_y": ("prop:1.8.exists_y", "A", "Prop 1.8, existence of Y (+ S-a)"),
    "prop_1_8_exists_z": ("prop:1.8.exists_z", "A", "Prop 1.8, existence of Y_{-1} (+ S-a)"),
    "prop_1_8_i": ("prop:1.8.i", "A", "Prop 1.8(i)"), "prop_1_8_ii": ("prop:1.8.ii", "A", "Prop 1.8(ii)"),
    "prop_1_8_iii": ("prop:1.8.iii", "A", "Prop 1.8(iii)"), "prop_1_8_iv": ("prop:1.8.iv", "A", "Prop 1.8(iv)"),
    "prop_1_8_v": ("prop:1.8.v", "A", "Prop 1.8(v)"), "prop_1_8_law_z": ("prop:1.8.law_z", "A", "Prop 1.8, Y_{-1} =d Y"),
    "thm_2_5": ("thm:2.5", "A", "Thm 2.5 (KMSW bijection)"), "cor_2_6": ("cor:2.6", "A", "Cor 2.6"),
    "prop_2_11_exists": ("prop:2.11.exists", "B", "Prop 2.11, first statement"),
    "prop_2_11_limit": ("prop:2.11.limit", "B", "Prop 2.11, second statement"),
    "prop_2_11_limit_properties": ("prop:2.11.limit_properties", "B", "Prop 2.11, third statement"),
    "lemma_2_13_boundaries": ("lem:2.13.boundaries", "B", "Lemma 2.13, first part"),
    "lemma_2_13_submap": ("lem:2.13.submap", "B", "Lemma 2.13, second part"),
    "lemma_2_14": ("lem:2.14", "B", "Lemma 2.14"),
    "lemma_2_15_right": ("lem:2.15.right", "B", "Lemma 2.15 (rightmost)"),
    "lemma_2_15_left": ("lem:2.15.left", "B", "Lemma 2.15 (leftmost)"),
    "lemma_2_18": ("lem:2.18", "B", "Lemma 2.18"),
    "lemma_2_19_leftmost": ("lem:2.19.leftmost", "B", "Lemma 2.19 (leftmost)"),
    "lemma_2_19_rightmost": ("lem:2.19.rightmost", "B", "Lemma 2.19 (rightmost)"),
    "exists_unique_quadrantLaw": ("eq:3.3-3.4.wd", "C", "(3.3)-(3.4): the conditioned law exists and is unique"),
    "prop_3_3": ("prop:3.3", "C", "Prop 3.3"), "lemma_3_6": ("lem:3.6", "C", "Lemma 3.6"),
    "prop_3_7": ("prop:3.7", "C", "Prop 3.7"), "lemma_3_11": ("lem:3.11", "C", "Lemma 3.11"),
    "lemma_3_14": ("lem:3.14", "C", "Lemma 3.14"),
    "prop_4_1": ("prop:4.1", "D", "Prop 4.1 (statement; proof in slice E)"),
    "lemma_4_7": ("lem:4.7", "D", "Lemma 4.7"), "lemma_4_12": ("lem:4.12", "E", "Lemma 4.12"),
}
# Lean definition name -> (owning slice, source item)
DEFINITIONS = {
    "Step": ("A", "the step set I (1.6)/(2.1)"), "Weights": ("A", "weights Ω with (1.3)-(1.5)"),
    "Weights.nu": ("A", "ν (1.7)-(1.8)"), "Weights.lawZ": ("A", "bi-infinite i.i.d. walk law"),
    "Weights.lawN": ("A", "one-sided i.i.d. walk law"), "IsBipolar": ("A", "Def 1.1"),
    "XDPKind.dist": ("A", "Def 1.2 (LDP/SDP)"), "Mnlr": ("A", "M_{n,ℓ,r} (Def 1.3)"),
    "Weights.lawMn": ("A", "Def 1.3 law (1.2)"), "KState.step": ("A", "Def 2.3 (one step)"),
    "runSteps": ("A", "Def 2.3 (procedure)"), "KReps": ("A", "map of a KMSW state"),
    "ConeWalk": ("A", "cone walks of Thm 2.5"), "coneEvent": ("A", "E(n,ℓ,r) (2.3)"),
    "xk": ("A", "boundary vertices x_k (L372)"), "yVtx": ("A", "y_k (L437)"), "zVtx": ("A", "z_k (L442)"),
    "IsBusemann": ("A", "Def 1.5"), "BusemannExists": ("A", "Def 1.5 (existence)"),
    "BusemannAlong": ("A", "Def 1.5 along a sequence"),
    "stage": ("B", "Def 2.9 (stages)"), "HalfPlane": ("B", "M_{a,∞} (Def 2.9)"), "Vtx": ("B", "M_{-∞,∞} (Def 2.9)"),
    "betaL": ("B", "β_n^L (L957)"), "betaR": ("B", "β_n^R (L957)"), "Weights.dual": ("B", "Ω* (2.12)"),
    "LocalMap": ("B", "rooted map classes, BS topology"), "LocalMap.mirror": ("B", "reflection ϕ (Lemma 2.14)"),
    "Weights.IsPlaneLaw": ("B", "law of (M_{-∞,∞}, λ0)"), "Weights.lawMnRooted": ("B", "M_n rooted at a uniform edge"),
    "IsLeftmostGeodesic": ("B", "Def 2.16 (leftmost)"), "IsRightmostGeodesic": ("B", "Def 2.16 (rightmost)"),
    "leftPart?": ("B", "M^L (Lemma 2.19)"), "rightPart?": ("B", "M^R (Lemma 2.19)"),
    "Weights.lawMLR": ("B", "Def 2.17 law (2.14)"), "eventR": ("B", "E(r) (2.15)"), "tauR": ("B", "τ_r (Lemma 2.18)"),
    "ladderH": ("C", "ladder process (3.1)"), "Weights.U": ("C", "renewal function (3.2)"),
    "IsQuadrantLaw": ("C", "h-transform (3.3)-(3.4)"), "quadA": ("C", "A_n (3.5)"), "quadB": ("C", "B_n (3.5)"),
    "CutVertex": ("C", "Def 3.2"), "IsQMostGeodesic": ("C", "Def 3.5"), "qSideMap": ("C", "M̂^L, M̂^R (Prop 3.7)"),
    "IsBead": ("C", "Def 3.13"), "firstBead": ("C", "first bead D (L1923)"),
    "conditionedLimitPath": ("C", "limit of Lemma 3.11"), "diffusiveWalk": ("C", "rescaled walk of Lemma 3.11"),
    "betaV": ("D", "β_n (4.1)"), "hatMap": ("D", "M̂_{n,∞} (§4.1)"), "hatMap'": ("D", "M̂′_{n,∞} (§4.1, AUTO-13)"),
    "tauK": ("D", "τ_k (4.2)"), "thetaX": ("D", "θ_k, θ_k^- (4.4)"), "sliceG": ("D", "G_k (Def 4.6)"),
    "sliceH": ("E", "H_k (Def 4.11)"),
}


def main() -> None:
    man = json.loads((ROOT / "frozen-anchor-manifest.json").read_text(encoding="utf-8"))
    by = {a["export"].removeprefix(NS): a for a in man["anchors"]}
    missing = [n for n in list(THEOREMS) + list(DEFINITIONS) if n not in by]
    if missing:
        raise SystemExit(f"not in manifest: {missing}")
    rows = []
    for n, (nid, sl, item) in THEOREMS.items():
        rows.append((nid, "theorem", sl, item, by[n]))
    for n, (sl, item) in DEFINITIONS.items():
        nid = "def:" + n.replace("'", "_prime").replace("?", "_opt").replace("!", "_bang")
        rows.append((nid, "definition", sl, item, by[n]))
    md = ["# Frozen anchors in the graph (generated by tools/make_anchor_table.py from frozen-anchor-manifest.json)", "",
          "Copy these identity fields exactly into the node you own (FROZEN_FILE = path, FROZEN_DECL = export, "
          "FROZEN_ANCHOR_ID = manifest id, FROZEN_ABI_SHA256 = abi, CONTRACT_ID / CONTRACT_VERSION = contract). Theorem "
          "anchors are the graph roots; the definition anchors listed are `KIND: definition` nodes. Other source "
          "definitions are ordinary nodes with `-` in every FROZEN_* field.", "",
          "| node | kind | slice | source item | manifest id | FROZEN_FILE | FROZEN_DECL | FROZEN_ABI_SHA256 | contract | range |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for nid, kind, sl, item, a in rows:
        md.append(f"| `{nid}` | {kind} | {sl} | {item} | `{a['id']}` | `{a['path']}` | `{a['export']}` | "
                  f"`{a['abi_sha256']}` | `{a['contract']['id']}` v{a['contract']['version']} | {a['source']['range']} |")
    (ROOT / "graph/anchor-table.md").write_text("\n".join(md) + "\n", encoding="utf-8")
    (ROOT / "graph/anchors.json").write_text(json.dumps([r[0] for r in rows], indent=1) + "\n", encoding="utf-8")
    print(len(THEOREMS), "theorem roots;", len(DEFINITIONS), "definition anchors")


if __name__ == "__main__":
    main()
