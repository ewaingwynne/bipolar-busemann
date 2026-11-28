# Brief LL-D1: the eventually-constant (EC) measurability lemma; measurability of `ballOfHalf` and of `ballOfSub` restrictions

## Goal

This is packet LL-D1 of `review/plans/local-limit-design.md` (§5: pattern EC, D1, D2; packet table rows LL-D1/D2). The
§4 anchors need these measurability facts:
- `prop_4_1`: `IndepFun` of `hatMap ∘ shiftSeq · n` and `hatMap' ∘ shiftSeq · n`, and the law conjunct;
- `thm_1_6` and `thm_1_7`: measurable versions;
- `lemma_4_7` and `lemma_4_12`: `iIndepFun` of slices.

## Deliverables

1. **The EC lemma (generic).** Let `f_k : Ω → β` be measurable, with `β` countable and discrete. Let `f ω := some b` if
   `f_k ω = b` eventually, and `none` otherwise (or a `LocalMap`-valued limit of ball classes). Then:
   - `{f = some b} = ⋃_N ⋂_{k ≥ N} {f_k = b}` is measurable;
   - `f` is measurable.

   Also give the `LocalMap` version. A sequence of radius-`r` ball classes that is eventually constant for every `r`
   defines a measurable `Option LocalMap`-valued map; use `localOfRel` and `measurable_to_localClass_iff`
   (DLQG1 `BSLocalCylinderMeasurable`, allowed).
2. **`ballOfHalf`.** `ζ ↦ ballOfHalf ζ : Option LocalMap` is measurable on `ℕ → Step`. If only an a.e. statement is
   reachable, prove it for `W.lawN` and for every `μ` with `IsQuadrantLaw W 0 μ`, as `∃ g measurable, ballOfHalf =ᵐ g`.
   - Its radius-`r` ball is the ball of a late stage (`IsBallAtSub`) once the ball's vertices are interior.
   - Compare `exists_measurable_plane` (`Internal/Transport/CouplingPlane.lean`) for the plane analogue, the G6b
     machinery `ballOfSub_spec`, `ksub_ball_eq`, `lamLim`, `measurable_lamLim` (`Internal/Quadrant/Prop37{BallStab*,Lambda*}`),
     and `Phi.measurable_ball`.
3. **A generic `ballOfSub` criterion.** For edge sets `D ζ` and flags `Xm ζ` whose finite-stage traces are measurable
   and stabilise:
   - `ζ ↦ ballOfSub ζ (D ζ) (Xm ζ) (root ζ)` is a.e. equal to a measurable map;
   - state the stabilisation hypotheses abstractly, as a Prop package with a non-vacuity lemma (for example
     `D = univ` gives `ballOfHalf`).

   This is what `hatMap'` and the sides will use.
4. **The `hatMap` corollary, if B3F's BR2 has landed** (check `git log -- BipolarBusemann/Internal/Section4/`): a.e.
   measurability of `hatMap ∘ shiftSeq · 0` on `W.lawZ`, from 2 and B4's `zl_aemeasurable_Zhat_shift`
   (`Internal/Section4/ZhatLawMain.lean`). If BR2 is not there, skip this item and say so.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/LocalLimit/Meas*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/lld1/`. A Fable worker writes `Internal/Section4/Lemma413*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–3 (and 4 if possible) are proved, or after 4 hours, not earlier.

Report:
- files and signatures;
- approach;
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

