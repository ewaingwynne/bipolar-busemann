# Brief G78c: the face set, `BeadStageLink`, and the provider of `lemma_3_14`

## Goal

Lemma 3.14's frozen anchor `lemma_3_14` now hangs on one Prop, `BeadStageLink` (`Internal/Quadrant/BeadAssemble.lean`).
Everything else is committed:
- `beadNoEarlierCut : BeadNoEarlierCut` (`BeadLinkCut.lean`);
- `lemma_3_14_of_links` (`BeadAssemble.lean`);
- uniqueness `ksubDM_diso` (`BeadRestrictUnique.lean`);
- restriction `ksubDM_of_kiso` (`BeadRestrictStage.lean`, with the general one-step lemma `step_restrict` in
  `BeadRestrictStep.lean`);
- cut index `firstCutIdx_stage`, `leftBdyEdges_at_cut`, `rightBdyEdges_at_cut` (`BeadLinkIdx.lean`).

Prove `beadStageLink : BeadStageLink`. Then write the provider `Internal/Anchors/lemma_3_14.lean`, exporting
`BipolarBusemann.Internal.lemma_3_14` with exactly the frozen anchor's statement, as
`lemma_3_14_of_links beadStageLink beadNoEarlierCut W μ hμ n ℓ r M hM`.

Read first:
- the seven committed files above, and `BeadAssemble.lean`;
- the frozen definitions `Frozen/Infinite/{firstBead,SideEdgesHalf,LeftFacesHalf,FaceAdjHalf,faceSideHalf,faceIdOfDart,evLim}`,
  `Frozen/KMSW/{KSubDM,KIso,KState_faceCycle}` and `Frozen/Maps/{MAll_ofRel,Rep,isoSetoid,DIso,IsMnLR}`.

## Deliverables, in landing order

1. **Re-marking and `Rep` existence** (about 150 lines).
   - Moving the outer dart along the outer face preserves `IsMnLR` and the `isoSetoid` class: `DIso.outer` is face-level.
   - Stage `m` at an `A_{m+1}` time has a `Rep (m+1) ℓ r` with a `KIso`, via `exists_kreps_cone` with
     `w = ⟨(range m).map ζ, isConeWalk_of_quadA …⟩`.
   - Re-mark it so that its outer dart maps to `2 · e0`, where `e0 = UL_m[0] = ulEntry ζ 0`.
2. **Class uniqueness for `MAll.ofRel`** (about 150 lines).
   - A second candidate `M2 : Rep n' ℓ' r'` with eventual `KSubDM` data has `n' = m+1` (compose the two `e` bijections).
   - `ksubDM_diso` gives a `DIso`, and `leftLen`/`rightLen` are `DIso`-invariant. So `ℓ' = ℓ`, `r' = r`, and the classes
     are equal.
3. **Face persistence** (the key lemma). Let `m+1` be an `A ∩ B` time, so `UR_m = LL_m = []`. Then for every `k ≥ m` and
   every dart `d < 2(m+1)`: `faceIdOfDart (stageN ζ k) d = faceIdOfDart (stageN ζ m) d`. Hence
   `faceSideHalf ζ e σ = faceIdOfDart (stageN ζ m) (2e + [σ])` for `e < m+1`.
   - The face list grows by prepending (`faces = F ++ old.faces`, cf. `Emb.faces`), and `faceIdOfDart` uses `find?`. So
     what has to be shown is that no later face contains an old dart.
   - The only old darts on the outer cycle of stage `m` are `2·UL_m` and `2·LR_m + 1`.
   - `2·UL_m` is never consumed: `UL_stable` under `B_{m+1}` keeps the bead's `UL` as a prefix of every later `UL`, and a
     face step consumes only the top `x+1` `UL` edges, which lie above it.
   - `2·LR_m + 1` lies on the permanent lower boundary.
   - Inner darts of stage `m` are on recorded faces already, and the old face cycles are never rewritten.
   - Prove this one step at a time, in the style of `step_restrict`. Check the claim in Python first (see below).
4. **Face set** (`SideEdgesHalf ζ (leftBdyEdges ζ i ∪ rightBdyEdges ζ j) true = {e | e < m+1}`). After
   `leftBdyEdges_at_cut` and `rightBdyEdges_at_cut`, `P` is the set of edges of `UL_m ∪ LR_m`.
   - **(⊆) Closure.** The seeds are the left faces of `LR_m` edges, which are inner faces of stage `m` or `none`. One
     `FaceAdjHalf ζ P` step from an inner face `f` of stage `m` crosses an edge `e ∉ P` that bounds `f`. So `e < m+1`,
     and `e` is off the outer cycle of stage `m`, which means both sides are inner faces of stage `m`. Every edge
     bounding an inner face of stage `m` is `< m+1`.
   - **(⊇) Reachability, by induction on creation time.** Each inner face of stage `m` was created by a face step at some
     time `t ≤ m`. That step glued it along the top `x+1` edges of `UL(t−1)`, so their left darts are on its cycle.
     Take one such consumed edge `e`.
     - If `e ∈ LR_m`, the new face is the left face of an `LR_m` edge, so it is a seed.
     - Otherwise `e ∉ LR(t−1)`, because `LR` only grows as a prefix (`lemma_2_7_mono`). So the right side of `e` at time
       `t−1` is an inner face created earlier. Also `e ∉ P`: it was consumed, so `e ∉ UL_m`, and `e ∉ LR_m`. Hence
       `FaceAdjHalf ζ P` joins the new face to an earlier face, and the induction hypothesis applies.

     Then every `e < m+1` with `e ∉ P` is off the outer cycle of stage `m`, so its left side is a reachable inner face,
     and `e ∈ SideEdgesHalf`. Check the face-step gluing convention in `KState.step` / `stepFace` and in LL-T1's
     `RulePhi.lean` before relying on it. The exact count of consumed edges, `x` versus `x+1`, does not matter: one
     consumed edge is enough.
5. **`beadStageLink`.** Combine `firstCutIdx_stage`, 1, `ksubDM_of_kiso` (with `o = 2·e0`), 3, 4 and 2 to get
   `firstBead ζ = some ⟦M'⟧`.
6. **Provider.** Replace the body of `Internal/Anchors/lemma_3_14.lean`.

## Before writing Lean

`.lake/probes/g78b/oracle.py` and `gen.py` are the previous worker's oracle; you may keep and extend them. Add checks of:
- face persistence (deliverable 3), for every `k` up to the horizon;
- the induction claim of 4(⊇): every face created at time `t ≤ m` has a consumed edge that is either in `LR_m` or has an
  earlier inner face on its right.

Run them on a few thousand cut walks and report the counts. If a check fails, stop and report the counterexample.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Quadrant/BeadFace*.lean` and `BipolarBusemann/Internal/Quadrant/BeadStage*.lean`.
  - The provider stub `Internal/Anchors/lemma_3_14.lean` is the ONLY existing file you may edit.
  - Import the committed `Bead*` files; do not edit them.
  - Files are at most 1500 lines and have module headers.
- **Imports.** Any committed module that is not a DRAFT_SORRY anchor or its provider may be imported, including
  `Internal/Transport/*`, `Internal/CutGlue/*`, `Internal/Infinite/*` and `Internal/KMSW/*`.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_3_14 W μ hμ n ℓ r M hM` elaborates;
  - `#print axioms` for every new public theorem and for the provider;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 5.5 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/g78b/` and `.lake/probes/g78c/`.

## Ownership

ONLY new files `Internal/Quadrant/BeadFace*.lean` and `Internal/Quadrant/BeadStage*.lean`, the stub
`Internal/Anchors/lemma_3_14.lean`, and `.lake/probes/g78b/` and `.lake/probes/g78c/`. Another worker writes
`Internal/Quadrant/Regen*.lean`.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land each finished piece as a
building file as you go.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- the remaining gap, if any, with its precise statement.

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

