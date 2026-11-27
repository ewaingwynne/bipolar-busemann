# Brief K5a — `peel` on Q1-maps and `peel ∘ glue = id` (the injectivity half of Thm 2.5)

Goal: define the inverse step of the KMSW procedure on marked maps and prove that it undoes `glue`; this is what the
injectivity of `w ↦ class of runSteps w` (packet K6) consumes. Read `review/plans/thm25-design.md` §§3, 5, 6 (peel, the
face-shape corollaries, injectivity), and the oracle `peel` in `tools/ref/kmsw_inverse.py` (L121–L176; `_compact` L102–L119)
— **the oracle's `peel` is the reference definition; restricted to Q1 (`LL = []`, so `m = 0` in case (c)).**

Existing material (read signatures; do not edit):
- K4a `BipolarBusemann/Internal/KMSW/Q*.lean`: `QMap` (completed `B` + `miss` + `UL UR LR LL`), `QIso` (+ `refl/symm/trans`),
  `IsQ`, `IsQ1`, `IsFinal`, `present`, `kmapQ`, `isQ_kmapQ_runSteps`, `fsHyp_of_isQ`, `IsQ.chain_upper/lower`.
- K4b `BipolarBusemann/Internal/KMSW/Glue*.lean`: `IsStd`, `QIso.isQ/isQ1/isFinal/present_eq`, `Adm`, `glueN`, `glue M hM t`
  on `D ⊕ Fin (2 * glueN M t)`, `glue_congr`/`glueQIso`, `kmapQ_step` (+ `_east_a/_east_b/_face`), `isQ_glue_of_stage`,
  `present_glue`, `glueRho_east_a/_east_b/_face`, `glue_face_cycChains`, `glue_east_b_cycChain` (the explicit new cycles).
- K2 `BipolarBusemann/Internal/Maps/FaceShape*.lean`: `FSHyp`, `face_shape`, `vertex_shape`, `outer_shape_gen`, and the
  corollaries in `FaceShapeCor.lean` (`phi_eq_edgeInv_iff`, `rot_fixed_iff`, `tail_phi_edgeInv_iff`,
  `source_tail_phi_edgeInv`, `edgeInv_face_shape`, `not_outer_edgeInv_of_tail_phi`).

Deliverables (names indicative; rule 12):
1. `peelCase`: with `λ := M.UL.getLast`, the three cases decided by darts (design §3): (a) pendant `φ (α λ)`-test /
   head of `λ` has degree 1; (c) face, `tail (φ (α λ))`; (b) otherwise. Prove the dart tests agree with the oracle's
   `deg T = 1` / `outdeg s = 1` tests on Q-maps (FS corollaries), as far as you need them.
2. `peel (M : QMap D) … : Σ D', Step × QMap D'` (or a structure with the step, a dart type `D' := {d // kept d}`, and the
   map) for `IsQ1 M` with `2 ≤ present M`, exactly as the oracle: (a) delete `λ` (and its pendant vertex); `UL, LR` drop
   their last element; step `east`; (b) `miss λ`, `UL := UL.dropLast`, `UR := λ :: UR`, φ unchanged, same darts; step
   `east`; (c) the face cycle of `α λ` = forward run `μ_1..μ_q` then backward run of `y+1` darts ending at `α λ`; delete
   `λ, UR[:y]`; `UL := UL.dropLast ++ (μ_1..μ_q)`, `UR := UR.drop y`; step `face (q-1) y`; the new outer cycle replaces the
   two old cycles (as `_compact`). The output must satisfy `IsStd` (no missing in `B`, outer dart on the outer list), so that
   K4b's transport applies. Whatever structural facts the definition needs (e.g. "the backward run is `α` of `UR[y-1..0]`
   then `α λ`") are proved from `IsQ1` + FS, or taken as hypotheses of a *conditional* helper only if K5b will prove them —
   say which.
3. `peel_iso : QIso M N → (peel M).step = (peel N).step ∧ Nonempty (QIso (peel M).map (peel N).map)`.
4. **`peel_glue`**: for `M'` with `IsQ1 M'`, `IsStd M'`, `Adm M' t` and `M'` isomorphic to a stage (`QIso (kmapQ (runSteps w) _)
   M'`; use K4b's `isQ_glue_of_stage` for `IsQ (glue M' t)`): `(peel (glue M' hM t)).step = t` and
   `Nonempty (QIso (peel (glue M' hM t)).map M')`. Use K4b's explicit cycle lemmas: on `glue M' t` the peel case, `x`, `y`
   and the kept darts are read off directly.
5. Corollary for K6: `peel_kmapQ_step : (peel (kmapQ (s.step t) _)).step = t ∧ Nonempty (QIso (peel …).map (kmapQ s _))` for
   reachable `s` with `LL = []` and `Adm`, via `kmapQ_step` + `peel_iso` + `peel_glue`.

Not in scope (packet K5b, next): `peel_isQ` (IsQ1 preserved, `present` decreases by 1) and `glue_peel` for arbitrary Q1
maps. Design them so K5b can prove them: keep `peel` defined for every Q1-map with `present ≥ 2`, not only for glued maps.

Test on the oracle first if useful (`.lake/probes/k5a/`). Placement: new modules
`BipolarBusemann/Internal/KMSW/Peel*.lean`, ≤ 1500 lines each, module headers. Do not edit existing files. Never import
`Frozen/Anchors/*` or `Internal/Anchors/*`. Validation: `lake build` per module; `#print axioms` (probe, deleted); grep for
forbidden constructs. Hard rules `briefs/_hard_rules.md`. Ownership: ONLY new files `BipolarBusemann/Internal/KMSW/Peel*.lean`
and `.lake/probes/k5a/`. Another agent works on `graph/`.
Stop condition: deliverables 1–5 proved, or 4 hours (partial landings with exact status are useful: 1–3 first).
Report: files, signatures, approach, commands + outputs, axioms, deviations from the design, notes for K5b.
