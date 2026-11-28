# Brief LL-T4 packet (generic): one packet of `review/plans/llt4-design.md` §1.5

## Goal

The launch prompt names one packet id: T4b, T4c1, T4c2, T4d1, T4d2, T4e1 or T4e2. Read `review/plans/llt4-design.md`
in full: §1.1–§1.6, and the §A–§E exact statements for your packet. Prove that packet's row of the §1.5 table exactly as
specified: its "content" and "new lemmas" columns, using the listed committed lemmas.

Committed LL-T4 packets so far:
- **T4a** (`Internal/Transport/{Sel,MirrorBall,PartIso,PartIsoBall}.lean`):
  - `PartIso` with `ballCls_eq`, `unique`, `mono`, `comp`, `mirror_both`, `symm`, `reach_image`, `isSel_iff`, `refl`;
  - `exists_partIso_of_ballCls_eq`;
  - `RFMapOn.IsSel` and the selectors with their `_mirror` forms;
  - `ballMirrorIso`.
- **Later packets:** check `git log -- BipolarBusemann/Internal/Transport` for anything landed after T4a.

Use the design's exact statements. If one needs adjusting to be true, report the change.

## Placement, validation and ownership

- **Placement.** New files only, under `Internal/Transport/`, named after the packet: T4b →
  `{StageSel,SelBridge}*.lean`, T4c1 → `{Window,WindowLabel}*.lean`, T4c2 → `TimeMap*.lean`, T4d1 →
  `{MirrorPlane,MirrorSel}*.lean`, T4d2 → `MirrorVtx*.lean`, T4e1 → `FaceCorr*.lean`, T4e2 → `MirrorFace*.lean`.
  Each file is at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Probes.** Go in `.lake/probes/<packet>/`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when the packet is proved, or after 4 hours, not earlier.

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

