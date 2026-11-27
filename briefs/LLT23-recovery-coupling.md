# Brief LL-T23: walk recovery Φ on `LocalMap`, measurability, a.s. recovery WR, and the reflection coupling Ψ (packets LL-T2, LL-T3)

## Goal

This brief covers packets LL-T2 and LL-T3 of `review/plans/local-limit-design.md`. Read §4.3 (Φ, LOC-meas, WR, COUP) and
§4.5 (statements T2–T4).

They turn the finite rules of LL-T1 into a measurable map `Φ : LocalMap ⇀ (ℤ → Step)` that recovers the walk from the
plane map. They also give the coupling `Ψ` used by the reflection transport, which feeds Prop 4.1's first statement,
Argument 4.9 and Lemma 2.15 (leftmost).

## Proved material (committed; read the signatures)

- **LL-T1** (`Internal/Transport/Rule*`):
  - `Rule.step`, `Rule.pred`, `Rule.succ` on `RFMapOn`;
  - `rules_stage` (the rules hold on every stage);
  - `Rule.Agree` with `step_eq` / `pred_eq` / `succ_eq` (stabilisation under maps that agree on the read set);
  - `agree_step`, `ffMap`, `stageFF`.
- **LL-B23** (`Internal/LocalLimit/Ball*`): `kRF`, `ballCls_eq_of_embed`, `Reach_image`, `GEv`, `BFun`, `dc_stage`, and
  `ballOfPlane_ball_eq` (DC ii).
- **LL-B3b** (`Internal/LocalLimit/Exhaust*`): `ae_vertexExh`, `ae_oscZ`, `ae_ballOfPlane_ne_none`.
- **LL-B5** (`Internal/LocalLimit/Limit*`): `localMap_ball_compat`, `exists_isPlaneLaw`, `isPlaneLaw_unique`.
- **LL-C3** (`Internal/LocalLimit/Reflect`): `exists_planeLaws_mirror`, i.e. IS-1, sealed as `lemma_2_14`.
- **Mirror** (`Internal/Mirror/*`): `LocalMap.mirror`, `measurable_mirror`, `continuous_mirror`.
- **LL-B1** (`Internal/Infinite/*`): `Emb`, `Loc`, `glue_mono`, `present_is_lam`.
- **Frozen:** `Frozen/Local/*` (`LocalMap`, `RFMap`, `RFMapOn`, `ballCls`, `ballOfPlane`, `localOfRel`) and DLQG1
  `BSLocalCylinderMeasurable` (`measurable_to_localClass_iff`, which is allowed).

## Deliverables (names indicative; rule 12)

1. **LL-T2**
   - **Rules on `LocalMap`.** Define the rules on a point `m : LocalMap` by reading a ball large enough to contain the
     read set. Prove that this is well defined, i.e. independent of the ball radius once the read set is inside. Use
     `Rule.Agree` and the ball inclusions.
   - **Root shift.** Define `shiftRoot : LocalMap → Option LocalMap`, which moves the root by R3, and its inverse by R2. Then
     define `Phi : LocalMap → Option (ℤ → Step)` by `Phi(m)_n := R1(shiftⁿ m)`. Alternate R1 and R2 for `n < 0`. The domain
     is "all faces finite".
   - **LOC-meas.** A partial map on `LocalMap` is measurable when each radius-`r` ball of its value is determined, on a
     measurable domain, by a ball of the argument of measurable radius. This uses `measurable_to_localClass_iff`. Apply it
     to get `shiftRoot` and `Phi` measurable.
2. **LL-T3**
   - **WR (walk recovery).** `∀ᵐ ξ ∂W.lawZ, ∀ m, ballOfPlane ξ 0 = some m → Phi m = some ξ`.
     - The rules at `λ_n` read only darts at `s`, at `T` and on the two faces next to `λ_n`. On `VertexExh` these are
       interior in some stage, so their plane values equal their stage values, where `rules_stage` applies.
     - Use `ballOfPlane_ball_eq`, `dc_stage` and the LL-B1 embedding.
   - **COUP.** Let `Psi := Phi ∘ LocalMap.mirror ∘ (ballOfPlane_Ω · 0)`, a.e. defined and measurable. Then
     - (a) `(W.lawZ).map Psi = W.dual.lawZ`;
     - (b) a.s., `ballOfPlane_{Ω*} (Psi ξ) 0 = (ballOfPlane_Ω ξ 0).map mirror`.

     The proof is six lines of measure theory from IS-1 (`exists_planeLaws_mirror`, sealed `lemma_2_14`) and WR for `Ω*`.
     The set `G := {m | ballOfPlane_{Ω*}(Phi m) 0 = m}` is measurable and has full `μ^{Ω*}`-measure.

## Before writing Lean

Test numerically first. The design's §9 reports chain recovery 240/240 and 100/100 (`tools/ref/locallimit.py recover`).

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Internal/Transport/{Shift,Phi,Recover,Coupling}*.lean`, each at most
  1500 lines, with module headers.
- **Imports.** Sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or another
  provider.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.
- **Hard rules.** `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/Transport/{Shift,Phi,Recover,Coupling}*.lean` and `.lake/probes/llt23/`. Another worker writes
`Internal/Quadrant/Bead*` and `Internal/Anchors/lemma_3_14.lean`.

## Stop condition and report

Stop when 1 and 2 are proved, or after 4 hours. Partial landings are useful in the order T2, WR, COUP.

Report: files, signatures, approach, commands and their outputs, and axioms.
