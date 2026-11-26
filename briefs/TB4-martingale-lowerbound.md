# Brief TB4 — off-frontier infrastructure: a lower-deviation bound for martingales (abstract core of Lemma 3.12)

Reason (off-frontier): the analytic core of the direct route to Lemma 3.12 (`review/plans/fluctuation-design.md` §4,
Step 3 (i)–(iv); AUTO-10), stated abstractly ("prove TB4 as an abstract statement about any martingale with the listed
moment/QV hypotheses, then instantiate", design §10 risk 2). Pure probability on a filtered probability space; independent
of every frozen declaration.

Statement to prove (adapt the exact Lean form; keep it this general or more): on a probability space (Ω, μ) with a
filtration ℱ : ℕ → MeasurableSpace Ω (Mathlib `MeasureTheory.Filtration ℕ`), let ξ : ℕ → Ω → ℝ with ξ j strongly
ℱ (j+1)-measurable, and suppose there are constants V, C, η > 0, v > 0, n₀ such that for all j
- (martingale difference) μ[ξ j | ℱ j] = 0 a.e.;
- (conditional variance bound) μ[(ξ j)^2 | ℱ j] ≤ V a.e.;
- (conditional (2+η)-moment bound) μ[|ξ j|^(2+η) | ℱ j] ≤ C a.e. (or the unconditional bound ∫ |ξ j|^(2+η) ≤ C, if that
  suffices for your proof — say which);
- (quadratic variation lower bound) for all n ≥ n₀: Σ_{j<n} ∫ (ξ j)^2 dμ ≥ v n.
Then there are c > 0, p > 0, n₁ such that for all n ≥ n₁: μ{ω | Σ_{j<n} ξ j ω ≤ −c √n} ≥ p (as `μ.real … ≥ p`).
Proof route (design Step 3): truncate the increments at t = √n and re-centre (ξ^t_j := ξ_j 1{|ξ_j| ≤ t} − μ[ξ_j 1{|ξ_j| ≤ t} | ℱ j]);
E|N − Ñ| = o(√n) from the (2+η)-moment bound; E Ñ² ≥ v n/4 for large n; E Ñ⁴ ≤ C′ n² by the conditional fourth-moment
recursion (|ξ^t| ≤ 2t); Hölder E|Ñ| ≥ (E Ñ²)^{3/2}/(E Ñ⁴)^{1/2} ≥ c√n; E Ñ⁻ = E|Ñ|/2 (E Ñ = 0); Paley–Zygmund for Ñ⁻;
then Markov for |N − Ñ|. You may simplify (e.g. a fourth-moment-free route) if you prove the same conclusion.
If the conditional-expectation API makes the general statement too costly, an acceptable alternative is the same theorem
for ξ j := g_j(ω 0, …, ω j) on a product/trajectory space with "conditional" statements phrased as integrals over
ℱ j-measurable sets (state precisely what you proved).

Placement: `BipolarBusemann/Infrastructure/Probability/MartingaleLowerBound.lean` (split if > 1500 lines; module headers as
in `Infrastructure/Walk/Fluct/`). Validation: `lake build` of the module; `#print axioms` of the main theorem (probe in
`.lake/probes/tb4/`, deleted); grep for forbidden constructs; a non-vacuity example (i.i.d. ±1 signs).
Ownership: ONLY new files under `BipolarBusemann/Infrastructure/Probability/` and `.lake/probes/tb4/`. Another worker is
writing `review/audits/AU-M1-defs.md` and `.lake/probes/auD/`; do not touch them. Hard rules `briefs/_hard_rules.md`.
Stop condition: proved and building, or 4 hours — then report exactly what is proved and the obstruction.
Report: files, exact signatures, approach, commands + outputs, axioms.
