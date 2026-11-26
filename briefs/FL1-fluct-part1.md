# Brief FL1 — off-frontier infrastructure: fluctuation theory of an upward-skip-free walk, part 1 (FL1–FL5)

Reason for off-frontier work (recorded in STATUS): generic, source-independent infrastructure consumed by Lemmas 3.9, 3.10,
3.12, Prop 3.3, Lemma 3.14 and the law statement of Prop 4.1 (design `review/plans/fluctuation-design.md`, Part I, as
corrected by `review/source-audit/S3.md` §4: F5(e) bound 1/(μ − E[H;H>K])). It does not depend on any frozen declaration.

Goal: prove, in tracked Lean modules under `BipolarBusemann/Infrastructure/Walk/Fluct/`, the 1-D statements F1–F2 and their
inputs (design packets FL1–FL5): for an i.i.d. walk S_n = X_1 + … + X_n on ℤ with step law p : `Measure ℤ`
(`IsProbabilityMeasure`), satisfying
- (H1) upward skip-free: p{a > 1} = 0, and p{1} > 0;
- (H2) mean zero, finite variance: ∫ a² dp < ∞, ∫ a dp = 0 (σ² := ∫ a² dp);
build the walk on `ℕ → ℤ` with `Measure.infinitePi (fun _ => p)` (the vendored `BipolarBusemann.Infrastructure.Walk.iidLaw`
from `Infrastructure/Walk/StrongMarkov.lean` — reuse it, its `IsCoordStoppingTime`, `strongMarkov_inter`, `iterTime`,
blocks; and `IIDShift.lean`), and prove:
- **FL2** Wald I/II at bounded stopping times τ (w.r.t. the coordinate filtration): E S_τ = 0, E S_τ² = σ² E τ
  (Mathlib optional stopping applied to S_n and S_n² − σ² n; or directly).
- **FL3** reversal: for fixed n, (X_n, …, X_1) has the law of (X_1, …, X_n); consequences used below, e.g.
  P[S_i > 0, 1 ≤ i ≤ k] = P[S_k > S_j, 0 ≤ j < k]; the first-maximum decomposition 1 = Σ_{k ≤ n} a_k b_{n−k} with
  a_k := P[S_i > 0, 1 ≤ i ≤ k], b_m := P[S_i ≤ 0, 1 ≤ i ≤ m].
- **FL4 (F1)** persistence bound: with T := inf{n : S_n < 0}, ν₁ := p{1}, P[T > n] ≤ σ / (√2 ν₁² √(n+1)) for all n
  (design §2, F1 (i)–(iv); note σ² ≥ 2ν₁ is a lemma), hence T < ∞ a.s. and Σ_{j<n} P[T > j] ≤ 2 C₀ √n.
- **FL5 (F2)** recurrence upward: P[∃ n, S_n ≥ 1] = 1 (design F2; via Mathlib's CLT `tendstoInDistribution_inv_sqrt_mul_sum`
  or any other elementary route you prefer — e.g. F1 applied to the reflected walk is NOT available since −S is not
  upward skip-free; say which route you used).
Also FL1: a structure bundling (H1)–(H2) (name it e.g. `SkipFreeStepLaw`), with a non-vacuity example (p uniform on
{−1, 0, 1}).

Lean placement: new modules `BipolarBusemann/Infrastructure/Walk/Fluct/{Basic,Wald,Reversal,Persistence,Recurrence}.lean`
(names may differ; each ≤ 1500 lines; every file a `module` with `public import`, docstring, `public section`). Namespace
`BipolarBusemann.Infrastructure.Walk.Fluct`. Import only Mathlib, the vendored walk files, and (if useful) DLQG1 modules
listed in `BipolarBusemann/Infrastructure/DLQG1Imports.lean`.

Validation: `lake build BipolarBusemann.Infrastructure.Walk.Fluct.<Module>` for each new module (this builds into the
project's `.lake/build`; that is allowed for your own modules); `#print axioms` for every public theorem (via a probe in
`.lake/probes/fl1/`, deleted afterwards) ⊆ {propext, Classical.choice, Quot.sound}; no `sorry` anywhere (grep).

Hard rules: `briefs/_hard_rules.md` — repeat: no `sorry`/`admit`/`axiom`/heartbeat options in tracked files, not even
temporarily (draft in `.lake/probes/fl1/`); ≤ 1500 lines per file; no commits; no subagents; no background processes;
check new global names for clashes. You own ONLY `BipolarBusemann/Infrastructure/Walk/Fluct/` and `.lake/probes/fl1/`.
Another worker is writing `.lake/probes/surface/` — do not touch it.
Stop condition: FL2–FL5 proved and building, or 4 hours of work — then stop and report exactly what is proved, what is
missing, and the precise obstruction. Report: files, statements (exact Lean signatures of the main theorems), approach,
commands and outputs, axioms.
