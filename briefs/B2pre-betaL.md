# Brief B2-pre: deterministic β^L helpers for Lemma 4.2 (finite difference, initial segment, forward leftmost path)

## Goal

Read `review/plans/llt4-design.md` §2: the Q-D4 verdict, the replacement statements in §2.3 and the proof sketches in
§2.4. Lemma 4.2 (B2) needs only deterministic facts about `β_m^L` and `β_n^L`, not Lemma 2.15 left. Prove the §2.3
statements:
- `betaL_succ`
- `betaL_tail_eq`
- `betaL_symmDiff_finite`, the mirror of IN7's `ur_split` / `rightTimes_finite_diff`
- `betaL_segment`: `β_m^L \ β_n^L` is an initial segment with times in `[n, m)`, from the sealed `lemma_2_13_submap`
- `leftPathPlane_isSome`: the forward leftmost path exists. This is deterministic under `VertexExh` / `OscZ`.

Use the exact statements in the design. If a statement needs adjusting to be true, say so and report the change.

## Material (committed)

- **Sealed `lemma_2_13_boundaries`, `lemma_2_13_submap`, `lemma_2_15_right`**, with their chains `Internal/Boundary/*`:
  - `betaL_ul`, `bdy_L3`, `bdy_E3`, `bdy_B4`, the KL selector `LQ`, `leftIn_after_stage`;
  - `straddle_iff`, `betaL_lt`;
  - the IN7 analogues `ur_split`, `rightTimes_finite_diff`, `merge_of_tail`, `rightOutPlane_true_some`;
  - `PropsInOut.exists_out`.
- **B1** (`Internal/Section4/Lemma43*`).

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/BetaL*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b2pre/`. Another worker writes `Internal/Quadrant/Prop37*` and
  `Internal/Anchors/prop_3_7.lean`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when all five are proved, or after 4 hours, not earlier.

Report:
- files and signatures;
- any statement changes;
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

