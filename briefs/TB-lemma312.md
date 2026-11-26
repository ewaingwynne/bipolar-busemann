# Brief TB — off-frontier infrastructure: generic Lemma 3.12 (and the walk side of Prop 3.3) by the direct route

Reason (off-frontier): the walk-side content of Lemma 3.12 and Prop 3.3, generic in the step type (instantiated later
for the frozen `Step`/`Weights`); design `review/plans/fluctuation-design.md` §4 (Steps 1–4) and §3 H2 K4, H4; checked in
`review/source-audit/S3.md` §4 (AUTO-10). Independent of frozen declarations.

Available (read their signatures first, do not edit them):
- `Infrastructure/Walk/Fluct/*`: `SkipFreeStepLaw`, `walkSum`, `negTime`, `persistProb_le`, `sum_persistProb_le`,
  `renewalU` + (a)–(f), `ladderHeight`, …
- `Infrastructure/Walk/CondWalk/*`: generic `Phat q lstep x : Measure (ℕ → α)`, `Lsum`, prefix densities, Lemma 3.10
  `Phat_forever_ge`, regeneration `Phat_inter_Fnn`, Markov property `Phat_cyl_inter_shift`, K1 `qHat_le_three_smul`, K2,
  drift bounds, `RStepSigns`/`RStepData`, K3′ `qHat_rstep_ge_le`, K5 `lintegral_Phat_zero_inv`, `Phat_zero_level_lt_le`.
- `Infrastructure/Probability/MartingaleLowerBound.lean`: `martingale_lower_deviation_of_integral_moment`.
- vendored `Infrastructure/Walk/StrongMarkov.lean`, Mathlib Doob `maximal_ineq`, DLQG1 `RenewalCountDichotomy`
  (`ae_infinite_of_geometric_count`, allowed import).

Generic setting: as in HT1 plus `rstep : α → ℤ` with `RStepData q lstep rstep` (signs + integrability/centring), a finite
(2+η)-moment of `rstep` under q, and K4's input: some support point s₂ with lstep s₂ < 0 (exists by mean zero — prove it).
Define on step sequences ω : ℕ → α (with R_n := Σ_{i<n} rstep (ω i), L_n := Lsum): A_n := {R_n ≤ R_j − 1 ∀ j < n},
B_n := {L_j ≥ L_n ∀ j ≥ n} (paper (3.5)).

Prove:
- **TB1** reduction: Σ_n Phat 0 (A_n ∩ B_n) = Σ_k E^[1{τ_k < ∞} / U(L_{τ_k})] (τ_k first hitting time of −k by R; R is downward
  skip-free since rstep ≥ −1) via the Markov property + Lemma 3.10 (s = 0); and the sufficient condition (G).
- **TB2** E^ L_n ≤ 2 C_d C₀ √n and Doob: Phat 0 {max_{j≤n} L_j ≥ K√n} ≤ 2 C_d C₀/K (L̂ nonneg submartingale under Phat 0 —
  extend the cylinder submartingale statement if needed).
- **TB3** K4: q(x) := Var_{qHat x}(rstep) ≥ v₀ > 0 for x ≥ x₁; E^[Σ_{j<n} q(L_j)] ≥ v₀ n/2 for n ≥ n₀.
- **TB5** the martingale N_n = R_n + Σ_{j<n} D(L_j) under Phat 0 satisfies the hypotheses of TB4 (with ℱ the coordinate
  filtration), so Phat 0 {R_n ≤ −c√n/8} ≥ c₃/2 for large n; then (G) and Lemma 3.12: Σ_n Phat 0 (A_n ∩ B_n) = ∞
  (`tsum … = ⊤` in ℝ≥0∞).
- **TB6 (Prop 3.3, walk side)**: with the regeneration (BG25 Lemma 4.9 general form: the event {T_m = n} is
  (F_n-event) ∩ B_n, and conditionally the future is Phat 0), a.s. under Phat 0 infinitely many n with A_n ∩ B_n
  (via `ae_infinite_of_geometric_count`).
Non-vacuity: instantiate for the uniform law on {(1,−1), (−1,0), (0,1)} (triangulations) — a 3-element type with lstep,
rstep, checking all hypotheses.
Placement: `BipolarBusemann/Infrastructure/Walk/CondWalk/Lemma312/*.lean` (≤ 1500 lines each).
Validation: `lake build` per module; `#print axioms` of main theorems (probe `.lake/probes/tb/`, deleted); grep.
Ownership: ONLY new files under `BipolarBusemann/Infrastructure/Walk/CondWalk/Lemma312/` and `.lake/probes/tb/`; you may add
small lemmas in NEW files elsewhere under `Infrastructure/Walk/CondWalk/` (never edit existing ones). Another worker edits
`.lake/probes/surface/`. Hard rules `briefs/_hard_rules.md`.
Stop condition: TB1–TB6 proved, or 4 hours — then report exactly what is proved, what remains, and the obstruction (a
partial landing of TB1–TB5 is useful). Report: files, exact signatures, approach, commands + outputs, axioms.
