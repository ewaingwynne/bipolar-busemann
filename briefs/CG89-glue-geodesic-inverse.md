# Brief CG89: the seam is the leftmost geodesic of the glue (CG8); cut and glue are inverse (CG9)

## Goal

This brief covers packets CG8 and CG9 of `review/plans/maps-side-design.md`. Read §3.3 (steps S14 and S15), §3.7 and §3.8.
The packets continue the Lemma 2.19 chain after CG7, which is committed.

## Existing material (read the signatures; do not edit)

- **CG7** (`Internal/CutGlue/Seam*`): `SeamCfg`, `glueMap`, `glueRep`, `glue_congr`, `exists_cfg`, `isBipolar_glueFin`,
  `leftLen_glueFin`/`rightLen_glueFin`, `isRestriction_A`/`isRestriction_B`, and the seam facts below.
  - Embeddings and boundaries: `iA`/`iB` are the embeddings; `aL k` is the right boundary of `A`; `bU i` is the left
    boundary of `B`.
  - Seam identification: `iA (aL k) = iB (gB (bU (h-1-k)))`.
  - Rotation rules: `rotP_iA`, `rotP_iA_yA`, `rotP_iB`, `rotP_iB_bL`.
  - Face permutation: `phiP_iA_inner`, `phiP_iB_inner`, the outer cycle `ocyc`.
  - Vertices: `fV`/`gV`, `vertex_cross` (only seam vertices are shared), `cycA`/`cycB`.
- **CG6** (`Leftmost*`, `Parts*`): `IsMLRep`/`IsMRRep`, `existsUnique_leftmostGeodesic`, `leftmost_unique`, `parts_spec`,
  `cutLeft_isML`/`cutRight_isMR`, `isBipolar_of_diso`, `mall_eq_of_diso`.
- **CG45** (`Restrict*`, `Pieces*`): `exists_restriction`, `restriction_diso`, `cutLeft_diso`/`cutRight_diso`,
  `cutLeft_spec`/`cutRight_spec`.
- **CG23**: `IsSSPath`, side sets. **CG01**: `geodesic_prefix_suffix`, DIso transport.

## Deliverables (names indicative; rule 12)

1. **CG8 (S14).** For `A` with `IsMLRep X A` and `B` with `IsMRRep X B` (common seam length `h`):
   - the XDP distance from source to sink of `glueRep A B` is `h`;
   - the seam path is an XDP geodesic of the glue;
   - the seam path is *the leftmost* one (`IsLeftmostGeodesic`).

   Proof idea (design S14): a source-to-sink path of the glue splits into maximal segments inside `A`-darts and
   `B`-darts, separated by seam vertices (`vertex_cross`). Each segment between seam positions `i < j` has length at most
   (LDP), resp. at least (SDP), `j − i`, by `IsMLRep`/`IsMRRep` and the prefix property. Leftmostness: every geodesic of
   the glue stays in the `B`-side, because `A`'s right boundary is its unique geodesic (`IsMLRep`).
2. **CG9 (S15), the inverse laws.**
   - (a) `cut ∘ glue = id` on classes: for the glue `G = glueRep A B`, `leftPart? X ⟦G⟧ = some ⟦A⟧` and
     `rightPart? X ⟦G⟧ = some ⟦B⟧`. By 1, the leftmost geodesic of `G` is the seam. The left side darts of `G` are the image
     of `A`'s darts, so `isRestriction_A` together with `restriction_diso` identifies the left piece with `A`, and the same
     for `B`.
   - (b) `glue ∘ cut = id`: for `M` bipolar with leftmost geodesic `P`, gluing its two cut pieces gives a map `DIso` to `M`.
     Use the CG45 restrictions, the CG7 seam data, and rebuild the dart bijection.
   - The design flags (b) as the bookkeeping risk (a rotation splice on `Fin` dart types). It is the Fable candidate if
     this attempt fails. If (b) resists, land 1 and (a) and report the exact obstacle.
3. **Non-vacuity.** One concrete example of each law, such as the one-edge map or the digon cut along its leftmost
   geodesic. Use the two-edge examples of CG01/CG23 where convenient.

## Placement, validation, ownership

- **Placement.** New modules go in `BipolarBusemann/Internal/CutGlue/{SeamGeod,Inverse}*.lean`, under the namespace
  `BipolarBusemann.CutGlue`. Each file is at most 1500 lines and has a module header.
- **Porting.** Porting from DLQG1 `PlanarPathGlueGeodesic`/`PlanarPathCutGlueIso` is allowed under AUTO-21, with
  attribution. Report anything you port.
- **Imports.** Never import a DRAFT_SORRY anchor or any provider.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.
- **Hard rules:** `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/CutGlue/{SeamGeod,Inverse}*.lean` and `.lake/probes/cg89/`. Another worker writes
  `.lake/probes/r5/` and `review/plans/r5-candidate.md`; do not touch those.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. Land CG8 first.

Report:
- files, signatures and approach;
- commands and their outputs;
- axioms;
- anything ported;
- what remains.
