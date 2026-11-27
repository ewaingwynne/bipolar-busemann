# Brief K5c — the pendant and face cases of `peel_isQ1` and `glue_peel`; the surjectivity induction `surj_Q1`

## Goal

Finish packet K5 of `review/plans/thm25-design.md` (§§3, 5, 7; risk G1). K5b landed (commit 7e285d7, modules
`BipolarBusemann/Internal/KMSW/PeelQ*.lean`):
- `plan_ok` (all cases), `peel_adm` (all cases);
- `KState.base_case`;
- the whole **missingize** case: `missN_isQ`, `glueMissIso`, `missingize_result`;
- the structure lemmas `IsQ.pendant_shape`, `IsQ.face_data` and `back_run` (the backward run equals `α` of a `UR` prefix);
- `edgeInv_not_mem_outer`, `Plan.ok_of_cover` and `Plan.disj_of_cover`.

What remains, from K5b's report:
1. `peel_isQ1` for the **pendant** and **face** cases: the peeled map `mkMap` is a Q1-map, with `present` one smaller and
   `IsStd`.
2. `glue_peel` for those two cases: `Nonempty (QIso (glue (peel M).map _ (peel M).step) M)`.
3. `surj_Q1`: for every finite dart type `D` and `M : QMap D` with `IsQ1 M`, there is `w : List Step`, every step
   admissible along the run, with `Nonempty (QIso (kmapQ (runSteps w) _) M)` and `w.length + 1 = present M`. Prove it by
   strong induction on `present`, using `base_case`, `plan_ok`, `peel_adm`, the case results, `kmapQ_step`, `glue_congr`
   and `QIso.trans`.

## Suggested route (K5b's plan; improve it if you see better)

- **(a) `mkMap` is edge deletion.** For a kept dart `d`, `rot' d = rot^j d` for the least `j ≥ 1` with `rot^j d` kept,
  and all intermediate darts are removed. At the face junctions, `rot'` skips over `l`, respectively `α UR[y-1]`.
  - Kept `rot`-orbits correspond to the kept vertices.
  - The deleted vertices (the pendant top; in the face case `T = head l` and the internal vertices of the backward run)
    have no kept dart. This is the degree-2 fact: every dart at `T` is `α l` or `UR[0]`, and similarly at each `v_i`. It
    follows from (P3) and FS.
  - So `p3_ur`/`p3_ll`, acyclicity and uniqueness of the poles transfer.
- **(b) Planarity.** `IsPlanar` is `IsConnected ∧ eulerChar = 2` (DLQG1 `CombinatorialMap.lean` L93–L104), and
  `eulerChar_le_two_of_isConnected` gives `≤ 2`.
  - The lower bound needs `V' ≥ V − ΔV`, `E' = E − ΔE` and `F' ≥ F − ΔF`. In the face case ΔF = 1: two faces merge into
    the new outer face. In the pendant case ΔF = 0.
  - Connectivity of the peeled map: use a retraction `D → Kept` that sends the removed darts to adjacent kept darts.
    K5b suggests `{l, UR[:y]} ↦ φ(UR[y-1])` and `{α l, α UR[:y]} ↦ μ_1`, so that each step of a `rot`/`α` path maps to a
    `rot'`/`α`-path or stays put.
- **(c) Outer cycle.** Prove `(outerList (mkMap h)).map Subtype.val = P.newOuter` once. It gives `IsQ.outer_cycle` for the
  peeled map and `GlueHyp (mkMap h)` for `glue`.
- **(d) `glue_peel`.** Compare `glue_east_b_cycChain` and `glue_face_cycChains` (K4b) with `M.outerList` and with the face
  cycle `fwd ++ bwd ++ [α l]`, under the explicit equivalence `Kept ⊕ Fin (2 · glueN) ≃ D`.
  - Pendant: `inr 0 ↦ l`, `inr 1 ↦ α l`.
  - Face: `inr 0 ↦ l`, `inr 2i ↦ UR[i-1]`, `inr (2i+1) ↦ α UR[i-1]`.
  - Off those cycles, `gluePhi (inl k) = inl (ψ k)` and `ψ = φ`.

  `missingize_result` / `glueMissIso` are the model. To avoid rewriting dependent `mkMap hOK` terms, state lemmas over a
  plan `P` with `hP : P = planAt M l` and `subst`, and use `peel_of_ok (plan_ok h h2)` first.

## Order of work, and what to land if time runs out

1. (a), (b) and (c) as generic lemmas over a plan, which serve both cases.
2. The pendant case completely.
3. The face case.
4. `surj_Q1`.

If the face case resists, land the rest and also `surj_Q1_of_face`. This is a conditional helper with a distinct name: it
assumes exactly the face-case statements as hypotheses, so that the induction is ready the moment the face case lands.
Report the exact gap.

## Placement, validation, ownership

- **Placement:** new modules `BipolarBusemann/Internal/KMSW/PeelR*.lean`, ≤ 1500 lines each, with module headers. Do not
  edit existing files. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`.
- **Validation:** `lake build` per module; `#print axioms` in a probe (deleted afterwards); grep for forbidden constructs.
  Hard rules: `briefs/_hard_rules.md`.
- **Ownership:** ONLY new files `BipolarBusemann/Internal/KMSW/PeelR*.lean` and `.lake/probes/k5c/`. Another worker writes
  `Infrastructure/Arith/` and `Internal/LocalLimit/`.
- **Stop condition:** 1–3 proved, or 4 hours.

## Report

Files, signatures, approach, commands and their outputs, axioms, and what remains.
