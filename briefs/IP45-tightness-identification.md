# Brief IP45: V4 (start segment, tightness of the conditioned walk) and V5 (identification of the limit) (packets IP4, IP5; Lemma 3.11)

## Goal

This brief covers packets IP4 and IP5 of `review/plans/fluctuation-design.md` (§6, steps V4 and V5; packet list in §7).
They are the last mathematical steps before the statement assembly (IP6) of the frozen `lemma_3_11`. That anchor says the
conditioned walk started at `(0,0)` (`μ`, `IsQuadrantLaw W 0 μ`), rescaled as `diffusiveWalk`, converges in distribution
in `UniformOnFun ℝ≥0 (ℝ×ℝ) {compacts}` to `conditionedLimitPath W.rho B`.

## Deliverables

1. **V4, start segment and tightness** (design text: "From H2/F1/Doob: …").
   - `P̂[max_{j ≤ εn}(|L̂_j| + |R̂_j|) ≥ κ√n] ≤ C √ε / κ`. Write `|N|` for the martingale part of `L̂`: use Doob's `L²`
     inequality on `|N|`; the drift part is at most `C_D E[T ∧ εn]`.
   - `P̂[L̂_{εn} < ε√n] ≤ U(ε√n) P[T > εn] ≤ C√ε`, by K5 and F1.
   - Oscillation on `[εn, Tn]` via the h-transform density and Cauchy–Schwarz: `P̂_x[osc] ≤ C (P_x[osc])^{1/2}` for
     `x ≥ ε√n`. Combine with the free oscillation bound (IP1b `exists_delta_oscEvent_le`).
   - Conclude tightness of the laws of the polygonal conditioned path in `C(ℝ≥0, ℝ²)`. Reuse IP1c's `TightSet`
     (`isTightMeasureSet_of_osc`).
2. **V5, identification.**
   - Let `ν` be a subsequential limit (exists by tightness).
   - For every `ε > 0`, apply the Markov property of `P̂` at time `εn`: `Phat_cyl_inter_shift`, then V3 (IP3
     `condWalk_fdd_locUnif`, with its local uniformity in the start point) and the V2 Feller property (IP2
     `besKernel_feller`, `iterInt_besKernel_continuousOn`). Together these show that after time `ε` the fdd of `ν` are
     given by the BES(3)/orthogonal-BM semigroup started from the law of `ν` at time `ε`.
   - As `ε → 0`, the law at time `ε` tends to `δ_0` (V4), and the semigroup is Feller up to 0, including the χ₃ entrance
     (`besKernel_zero_eq_map`). So the fdd of `ν` are those of `conditionedLimitPath` from 0
     (`conditionedLimitPath_fdd`).
   - Fdd determine the law (IP1c `ext_of_gridVec`), so the whole sequence converges.
   - The design mentions a short corollary missing from IP2: `x ↦ E Φ((A^x, ρA^x + cB))` is continuous on `[0,∞)`,
     about 60–80 lines via `iterInt_besKernel_continuousOn` and `lintegral_indep_comp`.
3. **Transfer to the anchor's carrier.** Convergence of the step path `diffusiveWalk` in `UniformOnFun`, by the IP1c
   Slutsky route (`tendstoInDistribution_of_tendsto_dist`, `ConvStep*`). This may be left to IP6 if time runs out; say
   so.

## Material (committed)

- **IP1/IP1c:** `Infrastructure/Walk/Donsker/*`, `Internal/Walk/Donsker*`.
- **IP2:** `Infrastructure/Brownian/*`, `Internal/Walk/BesselConditioned`.
- **IP3:** `Infrastructure/Walk/Cond/*`, `Internal/Walk/Comparison*` (`condWalk`, `condWalk_fdd_locUnif`,
  `tendsto_condWalk_fdd`, `integral_Phat_eq_integral_mul_densR`).
- **CondWalk:** `Phat`, `Phat_cyl_inter_shift`, `Phat_inter_Fnn`, and the K-lemmas (`Infrastructure/Walk/CondWalk/*`;
  grep for K1–K5).
- **Fluct:** F1 persistence, the U bounds.
- **Lemma 3.12 chain:** `Infrastructure/Walk/CondWalk/Lemma312/*`, including Doob-type bounds (`Submart`, `Variance`).

## Placement, validation and ownership

- **Placement.** New files only: `Infrastructure/Walk/Cond/{Tight,Ident}*.lean` and `Internal/Walk/{CondTight,CondIdent}*.lean`.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/ip45/`. Another worker writes `Internal/Quadrant/Prop37*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–2 (and 3 if possible) are proved, or after 4 hours, not earlier. Land V4 first.

Report:
- files and signatures;
- the Mathlib API used;
- commands and outputs;
- axioms;
- the remaining gap.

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

