# Brief RIGID-CORE (Fable): the two rigidity cores `SegGeodCore` and `SegArcCore`, then `slices_determined`

## Goal

Prove `SegGeodCore` and `SegArcCore`, as defined in `Internal/Section4/SliceTransportFinal.lean` (exact statements
there). Then prove the unconditional `slices_determined`, uniform form, with the statement from
`review/plans/chain47-interface.md` §4, via `slices_determined_of_parts`.

`slices_determined` is one of the two remaining inputs of `lemma_4_7`. The other is Lemma 4.5, which another worker is
doing via `h1` and `h2`. Slice existence (`ae_sliceG_isSome`) is done.

## What the cores say

A radius-R `RestrPartIso f` between the side restrictions of two `SliceGood3` walks, rooted at `2 pm 0` ↦ `2 pm' 0`:
- **`SegGeodCore`:** for every slice `G_k` on the side, `f` carries the q-most geodesic prefixes up to coalescence onto
  the corresponding ones, and `θ' = θ`.
- **`SegArcCore`:** `f` carries the outer arc `B` of each slice frame onto the corresponding arc.

Read the commit messages of 58d6c87, 56374ec and b56c78b (`git log -1 --format=%B <sha>`). They record what previous
workers found missing.

## Suggested route (orchestrator's view; check it)

1. **Outer-face walk is intrinsic.** A radius-R PartIso commutes with `rot` and the edge flip on the reach, so it
   preserves the φ-orbit of the root dart up to length R.
   - What remains is to identify that walk with the stage outer cycle restricted to the side. Then the boundary
     vertices `x_{m+d}` (the successive outer-walk vertices with an outgoing present edge) and the arcs `B` are
     intrinsic.
   - Reuse the BALLDET machinery: `BallDetGlueSpec` (`KSub.orbit_mem`, `RestrSpec`, `SideReachId.*`),
     `BallDetGlueStar.star_next` (rotation at a frozen boundary vertex via J1) and `BallDetH2Stab`
     (`sideReachId_stage_iff`).
   - This also gives `SegArcCore` and the root/orientation part of `SegGeodCore`.
2. **Side-greedy without a new dictionary.**
   - **Distance exchange:** for vertices of the closed side of `P_m`, side distances equal M_{0,∞} distances. A path
     leaving the side is replaced by the segment of `P_m`, which is a geodesic, so it is extremal between its
     endpoints.
   - **Greedy rule matches:** by NC (`ae_nc`), `P_j` stays in the side, so the q-most out-edge in M_{0,∞} at each vertex
     of `P_j` is a side edge. The greedy rule toward a side cut vertex `w` therefore coincides in M_{0,∞} and in the
     side.
   - **Transport and uniqueness:** greedy paths are determined by rotation and distances to `w` inside the finite
     avoid-bead. A PartIso preserves both within the reach. Conclude with `isGreedy_unique` or a direct uniqueness
     argument.
   - Check whether `Internal/Quadrant/FinGeodGreedy*` / `greedy_consistency` can be applied in M_{0,∞} with a common
     cut vertex (`common_cuts`, `FinSep`), instead of building a dictionary for restrictions.
3. **`θ' = θ`.** Use coalescence minimality (`coalescence_spec`) and the transported segments.

## Placement, ownership, validation

- **New files only:** `BipolarBusemann/Internal/Section4/RigidCore*.lean`. Probes go in `.lake/probes/rigidcore/`.
- **Ownership:** a Sonnet worker writes `BallDetH2R*`; do not touch it.
- **Validation:**
  - `lake build` per module;
  - `#print axioms`;
  - the forbidden-construct grep;
  - `python3 -I tools/name_clash.py`;
  - `df -h ~` before builds; stop below 2 GB.

## Stop condition and report

Use about 5 hours, or stop when `slices_determined` builds unconditionally. If a sub-step resists, state it precisely,
prove the rest, and keep going.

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

