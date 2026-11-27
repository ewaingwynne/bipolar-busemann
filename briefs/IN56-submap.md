# Brief IN56: Lemma 2.13 submap: time dictionary, faces exist, straddling, and the provider of `lemma_2_13_submap` (packets IN5, IN6)

## Goal

This brief covers packets IN5 and IN6 of `review/plans/maps-side-design.md`. Read §4.1 (conjuncts F1–F6), §4.5 (this
packet: TD, FS-ex, Straddle, side preservation, F1–F6), §6 (packet table) and risks 6 and 7(ii) in §7. Prove the frozen
anchor `lemma_2_13_submap` (`BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean`) in its provider:
- module `BipolarBusemann.Internal.Anchors.lemma_2_13_submap`;
- export `BipolarBusemann.Internal.lemma_2_13_submap`, with exactly the anchor's statement.

The anchor says: a.s., for all `n`, the left faces of the path `pathTimes ξ n` are the face steps after `n`, and the right
faces are the face steps at or before `n` (F1, F2). It also describes the edge sets of the two halves (F3, F4), and says
that `betaL` times are `< n` and `betaR` times are `> n` (F5, F6).

## Proved material (committed; read the signatures)

- **`lemma_2_13_boundaries` is SEALED** (commit 4074145). Import the sealed anchor
  `BipolarBusemann.Frozen.Anchors.lemma_2_13_boundaries`, or its provider chain `Internal/Boundary/*`. The pieces
  you will use:
  - `bdy_U3`, `bdy_L3`, `bdy_R3`, `bdy_B4`, `bdy_E3`;
  - `betaR_ur`, `betaL_ul` (`betaR n (k+1)` is the time of `UR[k]`, and `betaL` the times of `UL.reverse`);
  - the KR/KL selectors `rightOut_after_activation`, `leftIn_after_stage`;
  - `urT`, `ulT`, `ur_hit`, `lr_hit`, `ur_track`;
  - `emb_run_coherent`, `planeEdgeTime_of_some`.
- **LL-B1** (`Internal/Infinite/*`): `Emb`, `Emb.faces`, `Loc`, `Loc.phi_transport`, `selTime_*`, `lamId`.
- **LL-B3b** (`Internal/LocalLimit/Exhaust*`, `BallExhaust`): `VertexExh`, `ae_vertexExh`, `OscZ`, `ae_oscZ`.
- **KMSW** (`Internal/KMSW/*`): `Good`, `Inv`, `Geo`; frozen `KState.faceCycle`, `mem_faceCycle_iff`, `face_not_outer`.
  Also the I10 fact that the non-outer `φ`-cycles are exactly the recorded faces.
- **Face ids** (`Internal/Quadrant/BeadFace*`, from G78c): `FacesShape` (`facesShape_stageN`), `faceIdOfDart_eq`,
  `faceIdOfDart_spec`, `faceCycle_lt`, `faceCycle_not_outer`. These are written for `stageN` (one-sided); the two-sided
  `stage ξ a k` is `stageN (shiftSeq ξ a) k`, so they transfer.
- **Frozen:** `Frozen/Infinite/{faceSidePlane,faceLeftOf,faceRightOf,FaceAdjPlane,LeftFacesPlane,RightFacesPlane,pathTimes,evLimBot,...}`.

## Deliverables (names indicative; rule 12)

1. **TD (time dictionary).** If `faceLeftOf ξ t = some jL` and `faceRightOf ξ t = some jR`, then `jR ≤ t < jL`,
   `ξ jL ≠ east` and `ξ jR ≠ east`.
2. **FS-ex.** Under `VertexExh ξ`, `faceLeftOf ξ t` and `faceRightOf ξ t` are `some` for every `t`. This is the double
   eventual limit; follow risk 6.
3. **Straddle.** `(jR(t) ≤ n ∧ n < jL(t)) ↔ t ∈ pathTimes ξ n`, and the side-preservation corollary.
4. **F1, F2.** For each: ⊆ by closure; ⊇ by strong induction on `j`, as in §4.5. For `RightFacesPlane` the induction
   goes upward with measure `n − j`.
5. **F3, F4, F5, F6.**
6. **Provider.** The a.s. event is `VertexExh ∩ OscZ`, together with what the sealed `lemma_2_13_boundaries` gives.

## Before writing Lean

The design reports N4: TD on 14,850 pairs, Straddle with 2,723 positive instances and 0 violations. Re-check TD, Straddle
and the induction step of F1 (⊇) with `tools/ref/kmsw.py` and `tools/ref/locallimit.py` (read-only; copy them into
`.lake/probes/in56/` to modify). Report the counts.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Boundary/{TD,FaceEx,Straddle,Submap}*.lean`, each at most 1500 lines,
    with module headers.
  - The provider stub `Internal/Anchors/lemma_2_13_submap.lean` is the ONLY existing file you may edit.
- **Imports.** Sealed anchors (including `lemma_2_13_boundaries`) and their provider chains are allowed. Never import a
  DRAFT_SORRY anchor or another provider.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_2_13_submap W` elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 4 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/in56/`.

## Ownership

ONLY new files `Internal/Boundary/{TD,FaceEx,Straddle,Submap}*.lean`, the stub `Internal/Anchors/lemma_2_13_submap.lean`,
and `.lake/probes/in56/`. Another worker writes `Internal/Quadrant/FinGeod*`.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land in the order TD, FS-ex,
Straddle, F1/F2, F3–F6, provider.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- any conjunct whose frozen text looked wrong (stop and report rather than prove a variant).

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

