# Brief B3F (Fable): finish Lemma 4.13: β_0 membership, E(M̂) = S₁ and the hatMap bridge, BR2

## Why you (Fable)

B3 is a designated Fable candidate (`review/plans/section34-design.md` §10, risk 2). Two Sonnet rounds landed the walk-
and stage-level bookkeeping, but stalled on the planar core. You are the project's only Fable worker. Use the full budget
and land pieces as you go.

## Read first

1. `CLAUDE.md`.
2. `briefs/B3-lemma413.md`, the original brief, with design row S51.4 and BR2 in `section34-design.md` §3 and §5.2.
3. Paper Lemma 4.13 and its properties (`source/paper.txt`; check against the PDF). (4.7) is taken literally; the
   oracle confirms it.
4. The committed `Internal/Section4/Lemma413*.lean` (6 modules): `lemma413_stage_ae`, `NRk`/`NLk`, `partition_times`,
   `ur_stack`, `ul_stack`, `P4_vertex`, `face_at_NL`, `Zhat`/`jdict`, `corner_phi`, `corner_isLeftOut`, `Z_corner`.
5. The Lemma 4.2 machinery (`Internal/Section4/{Beta*,BetaL*,Jordan*,Lemma42*}`): `section412`, `jordan_ae`,
   `lemma42_ae`, `ring_exists`.

## Remaining items, from the Sonnet worker's analysis; check it

1. **`β_0 ∋ Z` (Property 2 in the frozen form).** For each excursion `k`, the edges of
   `Z_k = ∂^L M_{N^R_k, N^L_k − 1}` are consecutive edges of `β_0`, i.e. of the frozen `betaEdgesHalf` / the
   `leftOutHalf` iteration from `λ_0^-`.
   - `Z_corner` already gives: every `f ∈ Z` is *a* leftmost-out candidate at its tail.
   - Still needed: uniqueness, since `KState.leftOut` needs a singleton filter.
     - The in-side comes from `leftIn_after_stage` (`Internal/Boundary/SelLStage`).
     - "No missing darts at `v`" comes from `Inv.snk_pres`, `Inv.src_pres` and `geo.miss`.
     - **The open part:** no later `UL`/`UR` edge has tail `v` (the `outerCycle` disjunct). Prove it with an invariant on
       later `UL` tails and `urV`, which needs injectivity of `UL` tails, i.e. the path is simple. Look in
       `Internal/KMSW/{Geo*,Inv*,QPaths*}` and `Internal/Quadrant/StructureBdy.lean` (`tails_inj`) first.
     - The first vertex `tail Z_1.head` can sit on `LL`. Handle it with the `LQ` / `corner_next` argument or a direct
       `LL` analysis.
   - Then induct on `k` with `P4_vertex`.
2. **Properties 1 and 3, `E(M̂_{0,∞}) = S₁`, and the bridge to the frozen `hatMap`.** Identify
   `{e | IsActiveEdge ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}` (or whatever the frozen `hatMap` uses; read it)
   with the `S₁` ids.
   - Use `lemma42_ae` / `jordan_ae` (no edge is both `S₁` and `S₂`).
   - Use G78c's `faceId_persist` / `faceSide_old` / `faceSide_new` (`Internal/Quadrant/BeadFacePersist.lean`) as the
     persistence model.
   - A closure argument directly on the stage lists is acceptable.
3. **BR2.** A.s. `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))`. Build a dart bijection between the
   restriction of `stageN ζ k` to `S₁` darts and `stageN (Zhat ζ) n`, with matching first-return rotation, by induction
   over excursion steps with `jdict`. Then use `ballCls` invariance and `localOfRel` extensionality.
   - Tools: `ksubDM_of_kiso`, `step_restrict`, `FirstRet` (`Internal/Quadrant/BeadRestrict*`), `ksub_ball_eq`,
     `exists_ksub` (`Internal/Quadrant/Prop37BallStab*`), `ShiftRel` (`Prop37ShiftStage`).

Simplify wherever the frozen definitions allow it. If a frozen definition looks wrong, stop and report it with
evidence.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/Lemma413*.lean`. Do not edit the 6 committed ones. Each file is at
  most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Probes.** Go in `.lake/probes/b3f/`; `tools/ref/quadrant.py lemma413` is the oracle.
- **Concurrency.** Another worker writes `Internal/Transport/FaceCorr*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when BR2 is proved, or after 4 hours, not earlier. Land in the order 1, 2, 3.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the remaining gap with its precise statement.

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

