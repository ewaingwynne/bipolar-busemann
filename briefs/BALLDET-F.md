# Brief BALLDET-F (Fable): prove `BallDet`, which gives Lemma 4.5 (`lemma45`)

## Goal

Prove `BallDet` (`Internal/Section4/RigidHdet.lean`, exact statement there). Then derive the unconditional `lemma45` (interface
statement in `review/plans/chain47-interface.md` §5) via the committed `lemma45_of_ballDet_only` (`Lemma45DoneMeas.lean`).
`lemma45` is the last missing input of `lemma_4_7` apart from the rigidity transport. Slice existence (`ae_sliceG_isSome`) is done.

## What is committed and ready

- **Toolkit and splice:** `RigidTk*` (restricted partial isos, `ksubDM_iff_of_restrPartIso`), `RigidHdetSplice`
  (`splice_firstRet_old(_spec)`).
- **Stage structure theorem:** `RigidHdetStruct*` (c0de0e9). It provides:
  - `IsTop` insertion corners, at most one block per vertex, the block's first return equal to `s.leftNb` (`block_chain`,
    `block_entry`, `block_exit`);
  - `glue_ins_fn`, `embV_run_cover`;
  - the boundary interface `FInv`/`IsIface`, with activated-stub flags missing → present (`fl1`, `fl2`);
  - `glue_struct_full`, `stub_not_shared`.
  - Open and oracle-only: block completeness, and "fwd UL corners are shared". Prove these if you need them.
- **Edge-set identifications (BD-S, e490a33):**
  - Clause 3, `ae_sideEdges_right_old_hat`, and clause 2, `ae_sideEdges_left_prime_hat`, hold a.s.
  - Clause 1, `sideEdges_left_old_prime_hat_of`, is conditional on:
    - `hOldL`: old faces are left faces of ι∘q for k ≥ 0;
    - `hOldNew`: a new face on the left of an old UL edge is a PrimeFace or an ι-image.

    Both hold in the oracle. Both should follow from face exhaustion for ζ₀ (L ∪ R), which may be available from the slice
    colourings (`SliceRegion*`, `SliceSFM*`, `SliceOuter*`: J1 `rightFaces_inter_leftFaces_empty`,
    `ae_slice_region_colour`) or from `jordan_ae`.
- **Ball machinery:** `Lemma45Ball*` (`ballOfSub_shift`, `shift_isBall_pair`, `ballOfSub_hat_canon`, `ae_ball_hat`,
  `ballOfSub_spec_of_root`), `PlaneRot*` (`EmbV.run`, `EmbV.rot_firstRet`).
- **Route:** `rigid-interface.md` §4, G2–G4, corrected by the oracle findings in the commit messages of 76a139f and c0de0e9:
  - some insertion darts are old-only;
  - the interface also includes activated UR stubs.

## Order

1. Discharge `hOldL` and `hOldNew` to get clause 1 a.s.
2. **G2 attachment.** At each radius r, the ball of the glued side map is the old map with, at each interface corner, the
   first-return block of the piece. Use the structure theorem and the set identifications.
3. **G3 β-gluing** for k ≥ 0: M̂′ and M̂ along β_τ.
4. **G4 assembly** of the three clauses: build the radius-R partial iso corner by corner (id on Old, the pieces' isos on the
   blocks), then conclude with `ksubDM_iff_of_restrPartIso`.
5. `BallDet`, then `lemma45`.

## Placement, ownership, validation

- New files only: `BipolarBusemann/Internal/Section4/BallDet*.lean` and `Lemma45Final*.lean`.
- Probes go in `.lake/probes/balldetf/`.
- A Sonnet worker writes `SliceTransport*`; do not touch it.
- Validate with `lake build` per module, `#print axioms`, the forbidden-construct grep, and `python3 -I tools/name_clash.py`.
- Check `df -h ~` before builds (about 9 GB free); stop below 2 GB.

## Stop condition and report

Use about 5 hours, or stop when `lemma45` builds unconditionally. If a sub-step resists, state it precisely, prove the rest,
and keep going.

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

