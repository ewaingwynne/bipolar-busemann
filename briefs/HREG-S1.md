# Brief HREG-S1: same-start stage extension, first-return rotation, ball engine (for `hreg`)

## Goal

Prove S1 of `review/plans/geom-hreg-interface.md` §1, with the statements given there. Any change to a statement must be justified
in your report, because a parallel Fable worker (S2, files `GeoMeasRegion*`, `GeoMeasHreg`) consumes the final theorem.

1. `structure SameStart s S`, and the step lemmas for `stepEast` and `stepFace`. Composition (`trans`) and `sameStart_stageN`:
   `stageN ζ K` extends to `stageN ζ (K + j)`, and likewise for `stage η a k ≤ k'`.
2. `SameStart.FirstRet`: the first return of `S`'s rotation to the old darts of `s` equals `s.leftNb`. This includes outer corners
   (risk R5: the wrap-around dart). Prove the one-step lemmas, then transitivity.
   - For `stepEast` with `UR = e :: UR'` the outer cycle is unchanged, which is the cheap case.
   - For `stepFace` the inserted darts lie in one outer gap.
   - The concrete list operations are `phiInv?`, `outerCycle` and the face cycles (`Frozen/KMSW/*`, `Internal/KMSW/*`).
   - The cross-start analogue `Infinite/EmbEast.lean` / `EmbFace.lean` and the BH3 first-return work `PlaneRotPerm.lean`
     (`arrange_firstRet`), `PlaneRotCorner.lean` and `PlaneRotMain.lean` (`EmbV.rot_firstRet`) are your templates.
3. `ballCls_ksub_eq_of_sameStart`: the analogue of `PlaneRotBall.ballCls_ksub_eq_of_embV`. It takes the sub-map sets and flags and
   an abstract vertex predicate `V` as parameters, exactly as in the interface.

## Placement, ownership and validation

- **Placement.** New files only: `BipolarBusemann/Internal/Section4/GeoMeasSame*.lean`. Probes go in `.lake/probes/hreg1/`.
- **Ownership.** Do not touch `GeoMeasRegion*`, `GeoMeasHreg*`, `Thm17*` or `Internal/Anchors/*`. The committed
  `GeoMeas{Root,Class,Fut,Past,Main}` are read-only.
- **Validation.** `lake build` per module, `#print axioms`, and the forbidden-construct grep. Check every new name against all of
  `BipolarBusemann/` with `grep -rn`. Run `df -h ~` before builds and stop below 2 GB.

## Stop condition and report

Use the full budget: about 4 hours, or until all three items build. Land each piece as a building file, and do not stop at a gap report.

Report:
- files and signatures;
- the exact final statement of `ballCls_ksub_eq_of_sameStart`;
- commands and outputs;
- axioms;
- any gaps.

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

