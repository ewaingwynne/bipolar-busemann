# Brief BH3: rotation-level sub-map embedding of half-plane stages into plane stages; `bh_hatMap`, `bh_hatMap'`

## Situation

Read `review/plans/prop41-design.md` §3.1 (BH) and the BH2 report summarised here. BH2 is committed:
`Internal/Section4/PlaneSub*.lean`, with `planeSubBall` and its a.s. existence for `hatEdges` / `hatEdges'`.

BH2 found that the design's route to `bh_hatMap` (the frozen `hatMap (shiftSeq ξ n)` equals `planeSubBall ξ (hatEdges ξ n) ∅ n`)
cannot use the interior-ball comparison. The root's endpoints `λ_n^±` are on the outer cycle of every finite half-plane
stage (`not_intV_head_lam_zero`). Two pieces are missing.

1. **The first-return rotation clause.** For `Emb s S π ψ` / `Loc` (LL-B1, `Internal/Infinite/*`), the first-return
   rotation of the plane stage `S`, restricted to the `π`-images of the darts of the half-plane stage `s`, equals the
   image of `rot_s`. This must hold **at outer-cycle darts too**. At the boundary vertices of `s`, `S` has extra darts:
   edges of times `< n`. Strengthen the embedding invariant (`EmbEast`, `EmbFace`, `EmbFaceR`, and BH1's `EmbV`) by this
   rotation clause and redo the east and face step induction. G78's `step_restrict` / `FirstRet`
   (`Internal/Quadrant/BeadRestrict*`) is the closest model: it is the same first-return idea, for time-extensions of one
   walk.
2. **The half-plane/plane side-edge dictionary.** Match the frozen half-plane edge set
   `{e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}` with `hatEdges ξ n`, and likewise for the
   `hatMap'` set and flags. That means matching `leftOutHalf`/`leftPathHalf`, `RightFacesHalf`, `FaceAdjHalf` and
   `faceSideHalf` with their plane counterparts.
   - BH1 has `faceSideHalf_eq_plane`.
   - B3F has `betaEdgesHalf_eq`, `leftPathHalf_bedge` and `hatEdges_eq_S1c` at the half-plane level.
   - B2/B2b have `hatEdges` at the plane level, with `lemma42_edges`.
   - These may combine into the dictionary cheaply. Check that first.
3. **`bh_hatMap` and `bh_hatMap'`.** From 1 and 2, `R_H r c → R_P r c` for the ball relations, plus the uniqueness
   argument in `PlaneSubMain`. That gives both, for all `n`, a.s.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/PlaneRot*.lean` and `Internal/Section4/PlaneDict*.lean`, each at most
  1500 lines. Do not edit committed files.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/bh3/`. Another worker writes `Internal/Section4/BR2Q*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 3 is proved, or after 4 hours, not earlier. Land in the order 2 (check for a cheap route
first), 1, 3.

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

