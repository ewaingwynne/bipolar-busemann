# Brief IP1: free Donsker theorem: finite-dimensional convergence and the oscillation bound (packets IP1a, IP1b; Lemma 3.11 route (b), step V1)

## Goal

This brief covers packets IP1a and IP1b of `review/plans/fluctuation-design.md` §6–§7 (Part V, Lemma 3.11; ruling R1:
formalize in full). Read §6 (the route: V1 is the free Donsker theorem) and the Part V packet list in §7. This is the
first of six packets toward the frozen anchor `lemma_3_11` (`BipolarBusemann/Frozen/Anchors/lemma_3_11.lean`). Do not
write its provider yet.

Write generic infrastructure, independent of `Step`/`Weights`, for an i.i.d. sequence of `ℝ²`-valued (or `ℤ²`-valued)
increments `ξ_i` with mean `0`, finite second moment and covariance matrix `Σ`. Let
`S_n(t) := n^{-1/2} Σ_{i < ⌊nt⌋} ξ_i` be the step path. (The anchor normalises each coordinate by `σ_L`, `σ_R`; any
fixed linear normalisation is fine.)

## Deliverables (names indicative; rule 12)

1. **IP1a, finite-dimensional distributions.** For `0 ≤ t_1 < … < t_k`, the vector `(S_n(t_1), …, S_n(t_k))`
   converges in distribution to the corresponding vector of a centred Gaussian process with covariance
   `min(s,t) · Σ`. Equivalently, the increments `S_n(t_j) − S_n(t_{j−1})` converge jointly to independent
   `N(0, (t_j − t_{j−1}) Σ)`. Route:
   - the Mathlib scalar CLT (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum` in
     `Mathlib/Probability/CentralLimitTheorem.lean`);
   - Cramér–Wold (`Mathlib/Probability/CramerWold.lean`, `tendstoInDistribution_iff_tendstoInDistribution_inner`);
   - independence of disjoint blocks of increments;
   - `⌊nt⌋/n → t` with Slutsky. Mathlib may have Slutsky-type lemmas for `TendstoInDistribution`; search first.

   State the limit through a `HasLaw` / `gaussianReal` / multivariate Gaussian (`Mathlib/Probability/Distributions`)
   that Mathlib provides. If the multivariate Gaussian is awkward, state the limit via characteristic functions or via the
   increments.
2. **IP1b, oscillation (tightness modulus).** For every `T`, `ε > 0`:
   `lim_{δ→0} limsup_n P[w_T(S_n, δ) > ε] = 0`, where `w_T` is the modulus of continuity on `[0, T]`. Use the
   Etemadi or Ottaviani maximal inequality together with the CLT tail, which needs only two moments. State the maximal
   inequality as a separate generic lemma.
3. **Instantiation.** Specialise both to the frozen walk: increments `ζ_i ↦ (L-step, R-step)` under the i.i.d. law of
   `W.nu`, normalised by `W.sigmaL`, `W.sigmaR`, with correlation `W.rho`, matching the anchor's `diffusiveWalk`. Find the
   committed i.i.d. law and moment facts first (grep `sigmaL`, `rho` and `Weights` in `Internal/Walk/*` and
   `Infrastructure/Walk/Fluct/*`).

## Proved material

- **Mathlib**: `CentralLimitTheorem`, `CramerWold`, `BrownianMotion/Basic` (`IsPreBrownianReal`), `Process/*`, `Distributions/*`,
  `IdentDistribIndep`, `TendstoInDistribution` (search for the API: `MeasureTheory.TendstoInDistribution` and continuous
  mapping lemmas).
- **Project**:
  - `Infrastructure/Walk/IIDShift.lean`, `StrongMarkov.lean`, `Fluct/*` (Wald, moments of `L` and `R`);
  - `Internal/Walk/*` (instantiation of `Weights`: `stepLaw`, moments, `sigmaL`, `sigmaR`, `rho`);
  - frozen `Frozen/Diffusive/{diffusiveWalk,conditionedLimitPath}` and `Frozen/Walk/*`.

## Before writing Lean

Use `lean-search-discovery` habits: grep Mathlib for the multivariate CLT, Slutsky, `TendstoInDistribution.prodMk`,
`continuous_map` lemmas, and Etemadi/Ottaviani. Write down the exact Mathlib names you will use in your report.

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Infrastructure/Walk/Donsker/*.lean`, generic, and
  `BipolarBusemann/Internal/Walk/Donsker*.lean`, the instantiation. Each file is at most 1500 lines, with module headers.
- **Imports.** Mathlib, committed project modules (not DRAFT_SORRY anchors or providers), and allowed DLQG1 modules only.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe;
  - grep for forbidden constructs.

## Disk

The disk is shared and tight, at about 3.9 GB free. Run `df -h ~` before each `lake build`. If less than 2 GB is free,
stop and report; do not delete anything outside `.lake/probes/ip1/`.

## Ownership

ONLY new files `Infrastructure/Walk/Donsker/*.lean`, `Internal/Walk/Donsker*.lean`, and `.lake/probes/ip1/`. Another
worker writes `Internal/Quadrant/InfGeod*` and `Internal/Anchors/lemma_3_6.lean`.

## Stop condition and report

Use the full budget: stop when 1–3 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3.

Report:
- files and signatures;
- the Mathlib API used;
- commands and their outputs;
- axioms;
- any remaining gap with its precise statement.

## Hard rules (verbatim from `briefs/_hard_rules.md`)

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarBusemann/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarBusemann/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarBusemann/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check).

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.

