# Audit brief AU-G6: sealed anchor `BipolarBusemann.prop_3_7` (Prop 3.7, independence of the two sides of the q-most geodesic from the source)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly; read it in full first. Read
`P/CLAUDE.md` and `P/ERRATA.md`: R5 and R6 (the repaired `IsQMostGeodesic` / `IsInfGeodesic`, which `qGeod` uses),
AUTO-26 (the finite sides follow BG25) and AUTO-27. Do not spawn subagents.

## Target

- **Anchor:** `thm.prop_3_7.v3`, SEALED. The implementation is `BipolarBusemann.Internal.prop_3_7`.
- **Baseline:** the R6 re-freeze `2ac4754` (tag `surface-v3`). The seal is the latest commit touching
  `BipolarBusemann/Frozen/Anchors/prop_3_7.lean`.
- **Source:** Proposition 3.7 and its stated changes to [BG25 §4.3] (`P/source/paper.txt`; check against
  `P/source/busemann.pdf`), and [BG25] Prop 4.7 (`P/source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`, around
  L1896 and L2196–2600).
- **Definitions in the closure:** `qSideMap`, `qGeod`, `qGeodFrom`, `IsQMostGeodesic` (v3), `IsInfGeodesic` (v2), `xk`,
  `ballOfSub`, `SideEdgesHalf`, `LocalMap` and its σ-algebra on `Option LocalMap`, and `IsQuadrantLaw`. The repaired
  definitions were audited in AU-G4; bind to that audit if their bytes are unchanged.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - Is `qSideMap left xdp side ζ 0` the paper's `M^L` / `M^R`? That is, the closed side, including the geodesic's
     vertices and edges, of the q-most geodesic from the source `x_0 = λ̂_0^-`, as a rooted infinite map rooted at the
     first geodesic edge. Is `IndepFun` on `Option LocalMap` the paper's independence of the two sides?
   - Are both `left` values (q = L, R) and both XDP kinds covered?
   - Is the a.s. `isSome` conjunct a faithful rendering of "the sides are defined"?
   - Is the hypothesis `IsQuadrantLaw W 0 μ` the paper's law of the quadrant map, P̂_{(0,0)}?
3. **Inhabitation.** `IsQuadrantLaw` has a solution (sealed `exists_unique_quadrantLaw`). The `IndepFun` conclusion is
   not vacuous: the sides are a.s. `some`, so the laws are non-degenerate.
4. **Seal.** The only change from the baseline is the proof body. Run `lake build`, `leanprobe.py axioms` and
   `tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the provider and skim `Internal/Quadrant/Prop37*.lean` (57 modules) and `Infrastructure/Probability/ReverseMart*`.
   - `product_formula_of_determined`, `prop_3_7_of_identification` and `BeadPiece` are conditional helpers or structures.
     Confirm the provider discharges them for the real objects, not by assumption.
   - Confirm that the only DLQG1 import used is the allowed `IIDHewittSavage`, and that no DRAFT_SORRY anchor or provider
     is imported.

Put transient checks in `P/.lake/probes/AU-G6/` and delete them afterwards. Run no full builds. Another worker writes
`Internal/Section4/*`; ignore it.

## Output

Write `P/review/audits/AU-G6-prop37.md` with the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
