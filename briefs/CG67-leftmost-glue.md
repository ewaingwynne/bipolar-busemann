# Brief CG67: leftmost geodesic and part functions (CG6); the glue construction (CG7)

## Goal

This brief covers packets CG6 and CG7 of `review/plans/maps-side-design.md`. Read §3.3 (steps S9, S10, S12 and S13), §3.5–§3.7
and §3.8 (calibration against DLQG1's chain).

The packets continue the Lemma 2.19 chain after CG45, which is committed. CG7 can start as soon as the classes and the
boundary-path facts of CG5 exist (design note), so do CG6 first and then CG7.

## Existing material (read the signatures; do not edit)

- **CG01** (`Iso*`, `Geodesic*`): DIso transport, class-level characterization of the `?` functions, geodesic existence,
  `geodesic_prefix_suffix`, `IsDartGeodesic`.
- **CG23** (`Separation*`, `LConn*`, `SideSets`): `IsSSPath`, `side_coloring`, `Lset`/`Rset`, `leftFaces_eq`,
  `sideDarts_*`.
- **CG45** (`Restrict*`, `Pieces*`): `exists_restriction`, `restriction_diso`, `cutLeft_diso`/`cutRight_diso`,
  `cutLeft_spec`/`cutRight_spec`, `exists_cutLeft`/`exists_cutRight`, `isOuter_cutLeft_iff`.
- **K2** (`Internal/Maps/FaceShape*`), and **K4b** `Glue*` as a model for dart-type sums and splices.
- **Frozen**: `Frozen/Geodesic/{IsLeftmostGeodesic,IsRightmostGeodesic,IsXDPGeodesic,leftPart_opt,rightPart_opt,geodLen_opt,
  IsLeftPart,IsRightPart}` and `Frozen/Maps/{MAll,MLR,MapWM,Rep,IsBipolar,leftLen,rightLen}`.

## Deliverables (names indicative; rule 12)

1. **CG6, leftmost geodesic and parts (S9, S10, S12).** For `M` bipolar and each `XDPKind`:
   - `existsUnique_leftmostGeodesic`. Use the greedy construction (the leftmost outgoing edge that lies on some geodesic),
     with uniqueness from the first divergence (design S10).
   - Class membership: the left piece lies in `ML ℓ h`, meaning its right boundary is its unique geodesic. The right piece
     lies in `MR h r` (S9).
   - The part functions are `some`: for every class `c` with geodesic length `h`,
     `leftPart? X c = some ⟨…⟩`, `rightPart? X c = some ⟨…⟩` and `geodLen? X c = some h` (S12).

   Do the same for the rightmost geodesic and the `OfRightmost` variants if they come cheaply. Otherwise state them for
   CG12 (mirror).
2. **CG7, glue (S13).** For representatives `A` of a class in `ML ℓ h` and `B` of a class in `MR h r`:
   - Define the glued map. The dart type is `GlueDart := {d : DL // α d ∉ rightPath A} ⊕ {d : DR // d ∉ leftPath B}`,
     identifying the right boundary of `A` with the left boundary of `B` position by position, orientations respected.
   - Define `edgeInv`, `tail` and `rot` for it. `rot` splices the rotation of `A` and the rotation of `B` at each seam
     vertex.
   - Prove the glued map is bipolar (planarity by Euler count; acyclic; poles; outer face), that `leftLen = ℓ` and
     `rightLen = r`, and `glue_congr`: `DIso A A₂ → DIso B B₂ → DIso (glue A B) (glue A₂ B₂)`.

   The template is DLQG1's `PlanarPathGlue*` (port with attribution under AUTO-21, generalized from degree 3).
3. **Non-vacuity.** Glue two one-edge maps into the digon. Check that the parts of the digon are the two one-edge maps.

## Testing, placement, validation

- Test first on the design's oracle: `tools/ref/geodesic.py` and the design's Appendix A, copied into a probe.
- Placement: new modules `BipolarBusemann/Internal/CutGlue/{Leftmost,Parts,Glue}*.lean`, at most 1500 lines each, with
  module headers. Report anything ported.
- Never import a DRAFT_SORRY anchor or any provider.
- Validation: `lake build` per module; `#print axioms` in a probe, deleted afterwards; grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/CutGlue/{Leftmost,Parts,Glue}*.lean` and `.lake/probes/cg67/`. Note that `Internal/KMSW/Glue*.lean`
already exists in another directory; avoid clashing names by namespacing under `BipolarBusemann.CutGlue`. A design worker
is reading the repository at the same time.

## Stop condition and report

Stop when CG6 and CG7 are proved, or after 4 hours. Land CG6 first.

Report the files, signatures, approach, commands and outputs, axioms, and what you ported.
