# Brief G78b: the two geometric links of Lemma 3.14, and the provider of `lemma_3_14`

## Goal

G78 (commit 6209edd) reduced the frozen anchor `lemma_3_14` to two named Props in
`BipolarBusemann/Internal/Quadrant/BeadAssemble.lean`:
- `BeadStageLink`: at the first `A_n ∩ B_n` time `m + 1`, the frozen `firstBead ζ` is the class of the stage map
  `stageN ζ m`.
- `BeadNoEarlierCut`: if `stageN ζ m` (at an `A_{m+1} ∩ B_{m+1}` time) represents a bead, then no `A_j ∩ B_j` holds
  for `1 ≤ j ≤ m`.

Prove both as theorems, then write the provider. The provider is module
`BipolarBusemann.Internal.Anchors.lemma_3_14`, exporting `BipolarBusemann.Internal.lemma_3_14` with exactly the frozen
anchor's statement. Its body is `lemma_3_14_of_links <hlink> <hcut> W μ hμ n ℓ r M hM`.

Read first:
- `BeadAssemble.lean`, i.e. the two Props, `BeadGood`, `beadCriterion_of_links`, `lemma_3_14_of_links`.
- The frozen definitions `Frozen/Infinite/{firstBead,firstCutIdx,leftBdyVtx,eastVtx,ulEntry,lrEntry,leftBdyEdges,rightBdyEdges,SideEdgesHalf,LeftFacesHalf,FaceAdjHalf,faceSideHalf}`,
  `Frozen/KMSW/{KSubDM,KIso,KReps}`, `Frozen/Maps/{MAll_ofRel,Rep,isoSetoid,DIso}` and `Frozen/Geodesic/IsBead`.
- `review/plans/section34-design.md` §4.3, S314.1–S314.2.
- The G78 report, summarised under "What G78 found" below.

## What G78 found (the previous worker's analysis; check it, do not trust it)

`BeadStageLink` needs four pieces:
1. **Cut index.** `firstCutIdx ζ = some (|UL_m|, |LR_m|)`, with `UL_m := (stageN ζ m).UL` and `LR_m := (stageN ζ m).LR`.
   Then `leftBdyEdges ζ i ∪ rightBdyEdges ζ j` is the set of edges on the outer cycle of stage `m`.
2. **Face set.** `SideEdgesHalf ζ (leftBdyEdges ζ i ∪ rightBdyEdges ζ j) true = {e | e < m + 1}`. This needs the dual
   connectivity of the bead, the fact that the left sides of the bead's left-boundary edges stay external, and the
   persistence of faces across stages. G78 judged this the hardest piece.
3. **Restriction.** For all large `k`, `KSubDM (stageN ζ k) {e | e < m+1} ∅ (2 * e0) M'.1`, where `e0 = ulEntry ζ 0`. That
   is, the first-return rotation of stage `k` restricted to the first `m + 1` edges equals the rotation of stage `m`.
4. **Uniqueness.** Two maps with `KSubDM` data for the same `(s, D, Xm, o)` are `DIso`, so `MAll.ofRel` gives `some`.

`BeadNoEarlierCut` needs:
- the dictionary between the KState lists `UL`/`LR` and `ulDarts`/`lrDarts`, with vertex identification;
- `IsBead` invariance under `KIso`/`DIso`;
- `cut_property`.

## Checked facts and tools you should use

- **Marked dart.** `kmap s` marks `outer = 2 * s.active`, while `firstBead` uses `o = 2 * e0`. `KIso.outer` only asks
  `(e M.outer).1 ∈ s.outerCycle`, and `DIso.outer` is face-level (`IsOuter ↔ IsOuter`). So the class does not depend on
  which outer dart is marked. You will need a re-marking lemma: a `Rep` with its outer dart moved along the outer face is
  in the same `isoSetoid` class. Check that `IsMnLR` is invariant under the move.
- **Already proved:**
  - `present_is_lam` (`Internal/Infinite/LamId.lean`): every present edge of stage `n` is `lamId ζ i` with `i ≤ n`.
  - `E_length_at_cut` and `presentCount_stageN` (`BeadCount.lean`).
  - `lemma_3_8_second` (stage `m` at a cut time: `UR = LL = []`, all edges present, source 0, sink `endId ζ (m+1) false`).
  - `lemma_3_8_iff`, `bead_vertex_iff`, `cut_property`, `path_visits_cut` (`Internal/Quadrant/Structure*`).
  - `UL_stable` (`Internal/Quadrant/Len.lean`): under `B`, the UL prefix of length `L̂(n)` is fixed for all later stages.
  - LL-B1 `Emb`/`Loc`/`Loc.phi_transport`/`endId_embed` (`Internal/Infinite/*`), a pattern for stage-to-stage transport.
  - LL-B23 `kRF`, `kRF_ksub`, `ksub_iso`, `isBallAtSub_univ_iff` (`Internal/LocalLimit/BallRF.lean`). These give the
    `KSub s univ ∅` existence and uniqueness for the flag-free `RFMap`, and are the template for the `KSubDM` versions you
    need.
  - CG4 `restrictMap`, `exists_restriction`, `restriction_rot_eq`, `restriction_diso` (`Internal/CutGlue/Restrict.lean`):
    finite-map restriction and uniqueness up to `DIso`.
  - KMSW: `kmap`, `Good`, `KState.good_stageN`, `inv_stageN`, `kreps_iff_coneEquiv`, the `GlueIso*`/`PeelQ*` outer-list
    lemmas (`Internal/KMSW/*`).
- **A generic statement worth trying first.** A KMSW step only adds edges, and inserts their darts into rotations at
  existing vertices; it never identifies vertices, because the missing-edge device prevents that. If so, the first-return
  rotation of `s.step x` restricted to the old edges is the rotation of `s`, and this composes over steps. Prove it for
  one step and iterate. Test it in Python first. If it is false in general (for example, for darts on the outer cycle),
  find the condition that holds from a cut time on, with `UR = LL = []` and `B`.

## Deliverables (names indicative; rule 12)

Partial landings are useful in this order.
1. **Uniqueness (small).** `KSubDM s D Xm o M → KSubDM s D Xm o M' → Nonempty (DIso M M')`. Then the class-level
   consequence for `MAll.ofRel`: `n`, `ℓ` and `r` are determined.
2. **`BeadNoEarlierCut`**, as a theorem with exactly that Prop's statement.
3. **Restriction.** `KSubDM (stageN ζ k) {e | e < m+1} ∅ (2 * e0) M'` for all `k ≥ m`, where `m + 1` is an `A ∩ B` time
   and `M'` is a re-marked `KIso` representative of stage `m`.
4. **Cut index.** `firstCutIdx ζ = some (|UL_m|, |LR_m|)`, together with the identification of `leftBdyEdges` and
   `rightBdyEdges` with the edges of `UL_m` and `LR_m`. Minimality uses the "no earlier cut" hypothesis of
   `BeadStageLink` and `lemma_3_8_iff`.
5. **Face set.** `SideEdgesHalf … true = {e | e < m+1}`.
   - (⊆) Closure: from a bead face, every `FaceAdjHalf` step crosses a non-`P` edge with id `< m+1`, so it lands in a bead
     face.
   - (⊇) Every bead edge not in `P` bounds a face reachable from the left face of an `LR_m` edge. Try induction on the
     creation time of faces (faces are identified with the id of the edge created with them). Oracle-test the exact frozen
     definition before proving.
6. **`BeadStageLink`** from 1, 3, 4 and 5. Then the provider stub `Internal/Anchors/lemma_3_14.lean`.

## Before writing Lean

Port the frozen `firstCutIdx`, `SideEdgesHalf`/`LeftFacesHalf`/`FaceAdjHalf` and the restriction claim to Python, in a
copy under `.lake/probes/g78b/` (start from `tools/ref/quadrant.py` and `tools/ref/kmsw.py`; do not edit `tools/ref/`).
Check items 3–5 on a few thousand quadrant walks, and report the counts. If any of them fails, stop and report the
counterexample: it may mean a frozen definition is wrong.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Quadrant/BeadLink*.lean` and `BipolarBusemann/Internal/Quadrant/BeadRestrict*.lean`.
  - The provider stub `Internal/Anchors/lemma_3_14.lean` is the ONLY existing file you may edit; replace its body.
  - Do not edit the committed `Bead{Law,Weight,Cone,Count,Cond,Assemble}.lean`; import them.
  - Files are at most 1500 lines and have module headers.
- **Imports.** Sealed anchors and provider chains are allowed. Never import a DRAFT_SORRY anchor or another provider.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_3_14 W μ hμ n ℓ r M hM` elaborates;
  - `#print axioms` for every new public theorem and for the provider;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 6 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop
and report; do not delete anything outside `.lake/probes/g78b/`. Build only the modules you need.

## Ownership

ONLY new files `Internal/Quadrant/BeadLink*.lean` and `Internal/Quadrant/BeadRestrict*.lean`, the stub
`Internal/Anchors/lemma_3_14.lean`, and `.lake/probes/g78b/`. Another worker is writing
`Internal/Transport/{Shift,Phi,Recover,Coupling}*.lean`.

## Stop condition and report

Stop when the provider is proved, or after 4 hours. Land in the order of the deliverables.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the Python oracle counts;
- the remaining gap, if any, with an honest size estimate.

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

