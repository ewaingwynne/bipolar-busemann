# Brief K5b — `peel_isQ` and `glue ∘ peel = id` on Q1-maps (the surjectivity half of Thm 2.5)

Goal: show that peeling a Q1-map gives a Q1-map with one present edge fewer, and that gluing the peeled step back
recovers the map up to `QIso`. This is the induction step of the surjectivity argument, design §7
(`review/plans/thm25-design.md` §§3, 5, 7; risk G1 in §7 and §10). It is the hardest local bookkeeping of Thm 2.5. Plan the
case split before writing Lean.

Existing material (read signatures; do not edit):
- **K5a, `Internal/KMSW/Peel*.lean`:**
  - `peel` is total. `PeelCase`, `peelCaseAt`, `faceTail`, `faceRuns`, `Plan`, `planAt`, `plan`, `Plan.rem`, `newOuter`,
    `psi`, `Plan.OK`, `Plan.Kept`, `mkMap`, `PeelResult`, `peel_of_ok`, `peel_of_not_ok`.
  - `peel_iso`, `Plan.Rel`, `Plan.mkMapIso` (an isomorphism from `mkMap` to any target).
  - `peel_glue_of_isQ`, `KState.peel_glue`, `KState.peel_kmapQ_step`.
  - The case facts proved there for glued maps (`PeelGlueEast`, `PeelGlueFace`) are the model for the general case.
- **K4b, `Glue*.lean`:** `IsStd`, `QIso.isQ`/`isQ1`/`present_eq`, `Adm`, `glue`, `glue_congr`/`glueQIso`, `kmapQ_step`,
  `present_glue`, and the cycle lemmas `glue_face_cycChains`, `glue_east_b_cycChain`, `glueRho_*`.
- **K4a, `Q*.lean`:** `IsQ` and its fields `p3_ur`, `p3_ll`, `disj`, `outer_cycle`, `source`, `sink`; `IsQ.chain_upper`/`lower`;
  `fsHyp_of_isQ`; `Good.vt_eq_iff`; `isSrc_iff`; `kmapQ`, `isQ_kmapQ_init`.
- **K2, `Internal/Maps/FaceShape*.lean`:** FS (i)–(iii) and the corollaries in `FaceShapeCor.lean`:
  - `phi_eq_edgeInv_iff`, `rot_fixed_iff`: pendant;
  - `tail_phi_edgeInv_iff`, `source_tail_phi_edgeInv`, `unique_out_of_isolated`: second forward dart;
  - `edgeInv_face_shape`, `not_outer_edgeInv_of_tail_phi`: the face of `α λ` and its extremal corners.
- **Oracle `tools/ref/kmsw_inverse.py`:** `peel` (L121–L176) and its `PeelError` checks. Each check is one structural fact
  you must prove from `IsQ1` + FS. T5/T6 (L404–L500) show that (P3) and disjointness are needed.

Deliverables (names indicative; rule 12). Fix `M` with `IsQ1 M` and `2 ≤ present M`:
1. `plan_ok : Plan.OK (plan M) M`. Then `peel M` is `mkMap` (via `peel_of_ok`).
2. `peel_isQ1 : (peel M).map.IsQ1`, `peel_isStd`, and `present (peel M).map + 1 = present M`, case by case:
   - **(a) pendant:** delete the pendant edge and its vertex.
   - **(b) missingize:** `|UL| ≥ 2`, by the P3 argument of design §3.
   - **(c) face:** the backward run is `α UR[y-1..0]` followed by `α λ`. Its internal vertices have degree 2 and are deleted
     with it. Prove planarity (Euler: ΔV, ΔE, ΔF), acyclicity, poles, outer cycle, disjointness, P3 at the new top
     (G1: the removed edges do not start at it, since its outdegree is ≤ 1) and `LL' = []`.
3. `peel_adm : (peel M).map.Adm (peel M).step`. In case (c) this is `x ≤ |UL'| - 1`: the consumed forward run lies in
   `UL'`.
4. `glue_peel : Nonempty (QIso (glue (peel M).map (peel_isStd …).1 (peel M).step) M)`.
5. Base case: `IsQ1 M → present M = 1 → Nonempty (QIso (kmapQ KState.init Good.init) M)`. A single edge, and
   `UR = []` by disjointness (design §7).
6. If time allows, the capstone `surj_Q1`: for every finite dart type `D` and `M : QMap D` with `IsQ1 M`, there is
   `w : List Step` with every step admissible along the run and `Nonempty (QIso (kmapQ (runSteps w) _) M)`. Prove it by
   strong induction on `present M`, using 1–5 together with `kmapQ_step`, `glue_congr` and `QIso.trans`. Also give
   `w.length + 1 = present M`.

Work strategy:
- Test each structural fact on the oracle first (`.lake/probes/k5b/`; T5 enumerates Q-markings for N ≤ 7).
- Prove the generic face-shape consequences once, for any `IsQ` map, then reuse them in all three cases.
- If one case resists, land the other two with exact status rather than leaving everything unfinished.

Placement: new modules `BipolarBusemann/Internal/KMSW/PeelQ*.lean`, ≤ 1500 lines each, with module headers. Do not edit
existing files. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`.

Validation: `lake build` per module; `#print axioms` in a probe, then delete it; grep for forbidden constructs. Hard rules:
`briefs/_hard_rules.md`.

Ownership: ONLY new files `BipolarBusemann/Internal/KMSW/PeelQ*.lean` and `.lake/probes/k5b/`. Another agent works on
`graph/`.

Stop condition: deliverables 1–5 proved, or 4 hours. Partial landings with exact status are useful.

Report: files, signatures, approach, commands and their outputs, axioms, what remains, and notes for K6/K7.
