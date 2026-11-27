# Brief CG23 — planar separation by a simple source-sink path, and the identification of the frozen sides (packets CG2, CG3)

## Goal

This brief covers packets CG2 and CG3 of `review/plans/maps-side-design.md`. Read the following first:
- §3.3, steps S3, S4 and S5;
- §3.4 ("where the frozen definitions bite", including N2);
- §7 risk 1;
- the packet table.

CG3 is the design's top risk. It is the Fable candidate if a Sonnet attempt fails, so plan it carefully and report
precisely where it gets stuck.

## Existing material (read; do not edit)

- **CG01** in `Internal/CutGlue/*`:
  - `faceEquiv`, `vtxEquiv`, the iff lemmas, `IsDartGeodesic`, `geodesic_prefix_suffix`, `exists_isXDPGeodesic`;
  - the one-edge and two-edge examples.
- **K2** in `Internal/Maps/FaceShape*`: FS (i)–(iii), `outer_shape`, `face_shape`, `vertex_shape`, `FSHyp.ofBipolar`.
- **K4a** in `Internal/KMSW/QMap.lean` etc.: patterns for orbit and vertex reasoning.
- **DLQG1**: `DirectedDistances.PlanarMap.PlanarFaceCycleSpace` (now allowed, AUTO-20) and `CombinatorialMapEulerBound`.
  Read the `PlanarPathCut*` files only as templates (AUTO-21 allows porting with attribution):
  - `pathCut_exists_side_coloring`;
  - `pathCut_darts_cover`;
  - `pathCut_offSeam_disjoint`;
  - `planar_cycle_eq_faceBoundary`.
- **Frozen**: `Frozen/Geodesic/{LeftFaces,RightFaces,SideDarts,FaceAdj,faceOf,MapFace,IsOuterFace,IsSimplePath,IsDartPathFromTo}`
  and `Frozen/Maps/IsBipolar`.

## Deliverables (names indicative; rule 12)

For `M` bipolar and `P` a simple dart path from the source to the sink:

1. **CG2 (S3, S4).**
   - **Side colouring.** Prove `∃ side : D → Bool` such that `side` is true on `P` and on the forward run `U` of the outer
     face, false on `α P` and on the backward run `Lr`, `φ`-invariant on inner darts, and `α`-invariant off the seam. Use
     the face cycle space (`PlanarFaceCycleSpace`): the closed path `P ++ α(Lr-run)` is a sum of face boundaries.
   - **Cover.** Define `Lset P` (resp. `Rset P`) as the closure of `U ∪ P` (resp. `Lr ∪ α P`) under `φ` on inner darts,
     `φ` inside the arc, and `α` off the seam. Prove that every dart is in `Lset P` or `Rset P`.
   - **Disjointness.** Off the seam, `Lset` and `Rset` are disjoint.
2. **CG3 (S5).** Identify the frozen sides with the colouring sets:
   - `LeftFaces M P = {faceOf d | d ∈ Lset P, ¬ IsOuter d}` and `RightFaces M P = {faceOf d | d ∈ Rset P, ¬ IsOuter d}`;
   - `SideDarts M P true = Lset P ∪ α (Lset P)`, and the same for `false`;
   - `S_L ∪ S_R = univ` and `S_L ∩ S_R = seam P`;
   - no inner face lies in both.

   The frozen `LeftFaces` / `RightFaces` exclude the outer face, while the arc closure seeds from outer arcs (design
   §3.4). The design checked their agreement numerically on all 11,333 simple source-sink paths of maps with at most 7
   edges. Prove it.
3. **Non-vacuity.** On the one-edge map and on a two-edge map, exhibit the colouring and the side sets.

## Testing, placement, validation

- Test the statements on the design's `frozen_check.py` from Appendix A of the design document: copy it into a probe and
  run it.
- **Placement**:
  - new modules `BipolarBusemann/Internal/CutGlue/{Separation,SideSets,LConn}*.lean`, each ≤ 1500 lines, with module
    headers;
  - ported files carry the AUTO-21 Apache-2.0 attribution header; list them in your report;
  - never import a DRAFT_SORRY anchor or any provider.
- **Validation**:
  - `lake build` per module;
  - `#print axioms` in a probe (deleted afterwards);
  - grep for forbidden constructs;
  - hard rules in `briefs/_hard_rules.md`.

## Ownership

ONLY new files under `BipolarBusemann/Internal/CutGlue/` with the prefixes above, plus `.lake/probes/cg23/`. Another
worker writes `Internal/LocalLimit/Limit*` and `Internal/Anchors/prop_2_11_limit.lean`.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. If CG3 resists, land CG2 completely and report exactly which identification
fails, where, and why.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- ported files.
