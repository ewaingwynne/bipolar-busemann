# Brief CG45 — restriction objects and bipolarity of the cut pieces (packets CG4, CG5)

## Goal

This brief covers packets CG4 and CG5 of `review/plans/maps-side-design.md`. Read §3.3 (steps S6, S7, S8), §3.4, §3.5 (the
cut map, concretely) and §3.6 (weight and size factorization). They continue the Lemma 2.19 chain after CG23, which is
committed.

## Existing material (read the signatures; do not edit)

- **CG01** (`Internal/CutGlue/Iso*`, `Geodesic*`): DIso transport, `IsDartGeodesic`, `geodesic_prefix_suffix`.
- **CG23** (`Internal/CutGlue/{Separation*,LConn*,SideSets}`): `IsSSPath`, `side_coloring`, `Lset`, `Rset`, `leftFaces_eq`,
  `rightFaces_eq`, `sideDarts_true_eq`/`false_eq`, `sideDarts_union`, `sideDarts_inter`, `leftFaces_disjoint_rightFaces`.
- **K2** (`Internal/Maps/FaceShape*`): `outer_shape` (UL-run then LR-run) and the corner corollaries.
- **K4b/K5** (`Internal/KMSW/{Peel*,PeelR*}`): `Plan.Kept` and `mkMap`, a worked example of deleting darts and re-forming
  `φ`. `PeelR1`–`PeelR4` (`Plan.Junc`, `sameCycle_keptRot_iff`, `two_le_eulerChar_kept`, `isConnected_keptCM`) are
  generic transfer lemmas you can reuse or imitate for first-return restrictions.
- **DLQG1** (allowed): `PermutationSplice` and `CombinatorialMapEulerBound` (`eulerChar_le_two_of_isConnected`).
- **Frozen:** `Frozen/Geodesic/IsRestriction.lean` (read precisely: the embedding, first-return rotation, marked face),
  `IsLeftPart`, `IsRightPart`, `SideDarts`, and `Frozen/Maps/{IsBipolar,leftLen,rightLen,faceType,Rep,MAll,MLR}`.

## Deliverables (names indicative; rule 12)

1. **CG4, restriction (S6, S7).**
   - **Existence.** For an `α`-closed dart set `S` with a chosen marked face (the frozen `IsRestriction` data), prove
     `exists_restriction`: some `M' : DirectedMapWithMissing (Fin N')` and embedding `ι` satisfy `IsRestriction M M' ι`
     with `range ι = S`. The first-return rotation restricted to `S` gives `M'`.
   - **Uniqueness.** Two restrictions with the same range and marked face are related by `DIso`.
   - **Faces of `S_L := SideDarts M P true`.**
     - Darts of an inner face of `S_L` keep their `φ`-cycle.
     - The remaining darts of `S_L` form exactly one `φ'`-cycle, the new outer face: the forward U-run followed by
       `rev P`.
     - Symmetrically, for `S_R` the new outer face is `P` followed by the reversed Lr-run.
     - Use the corner computation at the source and sink (`outer_shape`).
2. **CG5, the cut pieces are bipolar (S8).** For `M` bipolar and `P` a source-sink XDP geodesic (so in particular
   `IsSSPath`), the restrictions `M'` to `S_L` and `M''` to `S_R` satisfy:
   - `IsBipolar`: connected, `χ = 2` (count `V'`, `E'`, `F'`; the upper bound is `eulerChar_le_two_of_isConnected`),
     acyclic, unique source and sink on the outer face;
   - `leftLen M' = ℓ`, `rightLen M' = |P|`, `leftLen M'' = |P|`, `rightLen M'' = r`.

   Non-vacuity: check the pieces on the one-edge and two-edge maps. The design's oracle reports pieces of all maps of size
   ≤ 6 (545 maps); include a concrete small example.
3. Keep CG6 (uniqueness of the leftmost geodesic; `leftPart?` is `some`) out of scope. Do state the CG4 uniqueness in the
   form CG6 needs: the class of the restriction depends only on `S` and the marked face.

## Testing, placement, validation

- Test on the design's oracle first (`frozen_check.py` from Appendix A; copy it into a probe).
- Placement:
  - new modules `BipolarBusemann/Internal/CutGlue/{Restrict,Pieces}*.lean`, each ≤ 1500 lines, with module headers;
  - porting from DLQG1 `PlanarPathCut*` is allowed under AUTO-21, with attribution; report what you ported or adapted;
  - never import a DRAFT_SORRY anchor or any provider.
- Validation:
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs;
  - hard rules in `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/CutGlue/{Restrict,Pieces}*.lean` and `.lake/probes/cg45/`. Another worker writes
`Internal/LocalLimit/Props*` and `Internal/Anchors/prop_2_11_limit_properties.lean`.

## Stop condition and report

Stop when 1–2 are proved, or after 4 hours. Partial landings are useful in the order: CG4, then CG5.

Report:
- files, signatures and approach;
- commands and their outputs;
- axioms;
- ported or adapted files.
