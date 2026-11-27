# Brief G01: structure facts of the quadrant map and the full Lemma 3.8 (packets G0 and G1)

## Goal

This brief covers packets G0 and G1 of `review/plans/section34-design.md`. Read §4 (Section 3 anchors), in particular steps
S36.1–S36.5, and §8.1–8.2 (packet table and order). They start the `lemma_3_14` path G0 → G1 → G2 → G7 → G8. That path
does not depend on the frozen-definition question F1 (design §9), which is waiting for an author ruling. Do not touch
`IsQMostGeodesic`, `qGeod*`, `sliceH` or `lemma_3_6`.

## Existing material (read the signatures; do not edit)

- **P33** (`Internal/Quadrant/*`): `QInv`, `qinv_stageN`, `lengths_stageN`, `UL_stable`, `lemma_3_8_forward`, `ae_L_nonneg`,
  `ae_infinite_AB`, `isProbabilityMeasure_of_quadrantLaw`.
- **W1** (`Internal/Walk/*`): `Phat_forever_ge_frozen` (Lemma 3.10), `tsum_Phat_quadA_inter_quadB` (Lemma 3.12),
  `rstepData_nu`.
- **Generic walk theory** (`Infrastructure/Walk/CondWalk/*`): `qHat_rstep_ge_le` (domination of `R̂`), K5 occupation,
  `Phat_inter_Fnn` (regeneration), `ae_infinite_cutTimes`.
- **K0–K4a** (`Internal/KMSW/*`): `KState.Inv`, Lemma 2.7, `kmap_isPlanar`, `kmap_isAcyclic`, `isQ_kmapQ_runSteps`,
  `Good.vt_eq_iff`.
- **LL-B1** (`Internal/Infinite/*`): `glue_mono`, `present_is_lam`.
- **Sealed**: `exists_unique_quadrantLaw`, `prop_3_3`.
- **Frozen**: `Frozen/Infinite/{CutVertex,leftBdyVtx,eastVtx,ulEntry,lrEntry,edgeEnd,endId,stageN,HalfPlane,
  leftBdyEdges,evLim}` and `Frozen/Quadrant/*`.
- **Source**: `source/paper.txt` Def 3.1–Lemma 3.8, L1470–L1770, and the audit `review/source-audit/S3.md` P3–P5.

## Deliverables (names indicative; rule 12)

1. **G0 (S36.1, S36.2): almost-sure structure under `μ` with `IsQuadrantLaw W 0 μ`.**
   - `L̂ → ∞`.
   - `inf R̂ = −∞`.
   - Every `τ_k^R < ∞`, and there are infinitely many weak running minima.
   - The quadrant map has no missing edges, a unique source, and no sink.
   - The left and right boundaries are infinite simple paths, and `λ̂_0` is the first edge of the right boundary.
2. **G1 (S36.3–S36.5).**
   - The backward half of Lemma 3.8: a new cut vertex at `λ̂_n^-` implies `A_n ∩ B_n`.
   - The second statement of Lemma 3.8: the bead chain `M_{0,n_j−1}` lies between consecutive cut vertices.
   - The cut property: every path to ∞ visits each cut vertex.
   - XDP additivity across cut vertices.

   The P33 report notes that the backward half needs a geometric argument on the eventual boundary lists, together with
   `L̂ → ∞` and `inf R̂ = −∞` (both from G0).

## Testing, placement and validation

- Test first with `tools/ref/quadrant.py` (`lemma38`, `bead`) and probes.
- Place new modules in `BipolarBusemann/Internal/Quadrant/{Structure,Cut}*.lean`, each at most 1500 lines and with a
  module header.
- Sealed anchors and their provider chains are allowed imports. Never import a DRAFT_SORRY anchor or any provider.
- Validation:
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/Quadrant/{Structure,Cut}*.lean` and `.lake/probes/g01/`. Another worker writes
`Internal/CutGlue/Seam*`.

## Stop condition and report

Stop when G0 and G1 are proved, or after 4 hours. Land G0 first.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms.
