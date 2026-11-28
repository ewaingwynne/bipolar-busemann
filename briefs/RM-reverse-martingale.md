# Brief RM: L² convergence of conditional expectations along a decreasing sequence of σ-algebras (packet RM; Prop 3.7, S37.7)

## Goal

This is packet RM of `review/plans/section34-design.md` (§4.2, step S37.7; the table row in §8.1; the "reverse
martingale" row of the infrastructure table near line 264). Prop 3.7 (`prop_3_7`, G6) needs it.

Mathlib has Lévy's upward theorem but not the downward (backward) version. Only `L²` convergence is needed, not the a.s.
statement.

Write generic infrastructure:

1. **Downward L² convergence.** For a probability measure `P`, an antitone sequence of sub-σ-algebras `F : ℕ → MeasurableSpace Ω`
   (`F (k+1) ≤ F k ≤ m`), and `f ∈ L²(P)`: `E[f | F k] → E[f | ⨅ k, F k]` in `L²`, as `k → ∞`.

   The design's proof uses `condExpL2`, an orthogonal projection:
   - `P_k := condExpL2 (F k)`, and `P_l ∘ P_k = P_l` for `l ≥ k`;
   - Pythagoras: `‖P_k f − P_l f‖² = ‖P_k f‖² − ‖P_l f‖²`;
   - `‖P_k f‖` is antitone, so `(P_k f)` is Cauchy and converges to some `g`;
   - `g` is `⨅ F k`-measurable, since `g` lies in each closed subspace `L²(F k)`;
   - `f − g ⊥ L²(⨅ F k)`, so `g = E[f | ⨅ F k]`.

   Also state the version for `condExp` (`μ[f|F k]`), which is what consumers use, with convergence
   `eLpNorm (μ[f|F k] − μ[f|⨅ F]) 2 μ → 0`.
2. **Tail-trivial corollary.** If `⨅ k, F k` is `P`-trivial (every set in it has measure 0 or 1), then
   `E[f | F k] → E[f]` (a constant) in `L²`. Derive the corollary used by S37.7: for bounded `f, g` and events `E_k` with
   `P(E_k) → 1`, `E[E[f|F_k] E[g|F_k] 1_{E_k}] → E[f] E[g]`.
3. **Non-vacuity.** One example: the constant filtration, or the tail σ-algebras of an i.i.d. sequence, with triviality
   given by the allowed DLQG1 `iid_sequence_hs_zero_one` or Mathlib's Kolmogorov 0-1 law.

## Material

- Mathlib: `MeasureTheory.condExpL2`, `condExp`, `condExp_condExp_of_le`, `Lp` inner-product space,
  `orthogonalProjection` and its norm properties, `MeasureTheory.Martingale.Convergence` (the upward theorem, as a
  pattern), and `ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop` (Kolmogorov 0-1).
- Search for `condExpL2` lemmas first (`condExpL2_comp`, `norm_condExpL2_le`, `inner_condExpL2_left_eq_right`).

## Placement, validation and ownership

- **Placement.** New files only: `BipolarBusemann/Infrastructure/Probability/ReverseMart*.lean`, each at most 1500
  lines, with module headers.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/rm/`. Another worker writes `Infrastructure/Brownian/*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–3 are proved, or after 4 hours, not earlier.

Report:
- files and signatures;
- the Mathlib API used;
- commands and outputs;
- axioms;
- any remaining gap.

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

