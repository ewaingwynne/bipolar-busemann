# Brief SS (Fable): slice structure — region finiteness, SliceRestrData, outer face (hout)

## Goal

Implement `review/plans/rigid-interface.md` §2, "slice structure", using the probed statements given there and in its appendix.
Do the sub-lemmas in this order:

1. **S0**: face ids are stable.
2. **SFM**: the slice region is the finite dual-BFS region. Take the common-cut route for all `k`, as the interface recommends.
3. **J1**: no face lies on both sides of a single q-most geodesic.
4. **V1**: the two segments are vertex-disjoint before coalescence.
5. **O1**: the boundary edge exists for `k ≥ 1`.
6. `ae_slice_region_finite`, then `ae_sliceRestrData`. For (b), check the case `θ.1 = 0`.
7. **O2**: `ae_hout`, whose statement is verbatim the binder of `ae_sliceG_lengths_of_outer`.

Then assemble:
- `ae_sliceG_isSome`, via `ae_sliceG_isSome_of_restrData` (`SliceClassCond`);
- unconditional `ae_sliceG_lengths` and `ae_increment_eq_slice`, via `ae_sliceG_lengths_of_outer` and
  `ae_increment_eq_slice_of_outer` (`Thm17iLengths`).

**If time remains:** "S-late". This is the non-crossing clause NC that rigidity needs (interface §3), about 700 lines.

**Consumers:**
- B9b, the `lemma_4_7` provider: slice existence.
- `thm_1_7_i/ii`: through `hout`.
- C3b rigidity: through NC.

## Placement, ownership, validation

- **New files only:** `BipolarBusemann/Internal/Section4/SliceRegion*.lean` and `SliceOuter*.lean`.
- **Probes:** `.lake/probes/ss/`.
- **Ownership:** a Sonnet worker writes `Prop18Q*`, and another may write `RigidTk*`. Do not touch either.
- **Validation:**
  - `lake build` per module;
  - `#print axioms`;
  - the forbidden-construct grep;
  - `python3 -I tools/name_clash.py`;
  - `df -h ~` before builds; stop below 2 GB.
- **R6 quiver hazard:** name the carrier of every distance and path.

## Stop condition and report

Use about 5 hours, or stop when `ae_hout` and `ae_sliceG_isSome` build unconditionally. If a sub-lemma resists, state it
precisely, prove everything else, and keep going.

Report:
- files and signatures;
- statement changes, with reasons;
- commands and outputs;
- axioms;
- remaining gaps.

## Hard rules (verbatim)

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

