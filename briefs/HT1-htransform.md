# Brief HT1 — off-frontier infrastructure: the h-transformed walk (generic P̂), prefix densities, uniqueness, Lemma 3.10

Reason (off-frontier): generic infrastructure for the frozen anchor `exists_unique_quadrantLaw` and for Lemmas 3.8–3.12,
3.14, Prop 3.3, Prop 4.1 (law); independent of any frozen declaration (stated for an arbitrary countable step type).
Mathematics: `review/plans/fluctuation-design.md` §3 (H1, H2/K1–K5, H3, H4) with `review/source-audit/S3.md` §4
(K3′ domination coupling; H4 needs Lemma 3.10 with general s).

Setting (generic): a countable type `α` with `[MeasurableSpace α] [MeasurableSingletonClass α]`, a probability measure
`q : Measure α` (the 2-D step law), and `lstep : α → ℤ` (the first-coordinate increment) such that the image law
`p := q.map (fun s => (lstep s : ℤ))` satisfies `[SkipFreeStepLaw p]` (part 1–2 modules under
`BipolarBusemann/Infrastructure/Walk/Fluct/`: `renewalU p`, `sum_stepLaw_mul_renewalU` (harmonicity), `renewalU_zero`,
`renewalU_mono`, `renewalU_le`, `renewalU_add_le`, `add_one_div_mean_le_renewalU`, `tendsto_renewalU_div_atTop`,
`persistProb_le`, …). Use those; do not edit them.

Prove (new modules under `BipolarBusemann/Infrastructure/Walk/CondWalk/`):
- **HT1a** the kernel: for x : ℕ, the measure `qHat x := Σ_s q{s} · U(x + lstep s)/U(x) · 1{x + lstep s ≥ 0} · dirac s` on α
  is a probability measure (harmonicity); the Markov chain on states ℕ (the current L-level) driving step choices, and the
  law `Phat x : Measure (ℕ → α)` of the step sequence started at level x (via Mathlib `Kernel.traj` or DLQG1's allowed
  `DirectedDistances.Probability.CountableMarkovTrajectory`). (The second coordinate needs no state: it is a function of
  the steps.)
- **HT1b** prefix density (3.4): for every n and every word w : Fin n → α,
  Phat x {ω | ∀ i < n, ω i = w i} = (Π_i q{w i}) · U(x + L_w(n))/U(x) · 1{x + L_w(j) ≥ 0 ∀ j ≤ n}, where L_w(j) = Σ_{i<j}
  lstep (w i); and uniqueness: any probability measure on `ℕ → α` with these cylinder values equals `Phat x` (cylinders
  of the product σ-algebra form a π-system generating it). State the combined ∃! form.
- **HT2** facts K1–K5 of the design: domination `qHat x ≤ 3 • q` (pointwise on singletons; uses U(x+1) ≤ U(x) + U(1) and
  lstep ≤ 1), |w_x(a) − 1| ≤ U(|a|)/U(x), occupation identity E^[f(L̂_j)] = E[f(L_j) U(L_j); T > j] for nonneg f
  (in particular E^[1/U(L̂_j)] = P[T > j]), the drift signs of L̂ (submartingale) given lstep's skip-freeness.
  (The R-side facts K3/K3′/K4 need a second coordinate `rstep : α → ℤ` with `lstep s = 1 ↔ rstep s = −1` and
  `lstep s ≤ 0 → rstep s ≥ 0`: state them under these hypotheses as a separate structure.)
- **HT3** Lemma 3.10 (paper L1793–1808) in the generic form: for 0 ≤ s ≤ x,
  Phat x {ω | ∀ j, x + L_ω(j) ≥ x − s} = U(s)/U(x); and the regeneration statement H4: conditionally on
  {L̂ ≥ x forever}, the shifted walk has law Phat 0 — in cylinder form
  Phat x {prefix = w, ∀ j, x + L(j) ≥ x} = (Π q{w_i}) · U(L_w(n))/U(x) · 1{L_w(j) ≥ 0 ∀ j ≤ n}  (Lemma 3.10 with s = l_n − x).
Placement: `BipolarBusemann/Infrastructure/Walk/CondWalk/*.lean`, ≤ 1500 lines each, module headers as in `Fluct/`.
Validation: `lake build` of each new module; `#print axioms` of main theorems (probe in `.lake/probes/ht1/`, deleted);
grep for forbidden constructs. A non-vacuity instance: the three-step triangulation law (U(x) = x + 1 there) satisfies the
hypotheses.
Ownership: ONLY new files under `BipolarBusemann/Infrastructure/Walk/CondWalk/` and `.lake/probes/ht1/`. Another worker is
editing `.lake/probes/surface/` — do not touch it. Hard rules `briefs/_hard_rules.md`.
Stop condition: HT1a–HT3 proved and building, or 4 hours — then report exactly what is proved and the obstruction.
Report: files, exact signatures, approach, commands + outputs, axioms.
