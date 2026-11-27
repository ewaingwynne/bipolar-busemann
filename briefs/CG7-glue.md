# Brief CG7: gluing an ML piece and an MR piece along the seam (packet CG7)

## Goal

This is packet CG7 of `review/plans/maps-side-design.md`. Read §3.3, step S13 (the full construction and the proof plan),
§3.5–§3.8, and the packet table. It is the inverse of the cut built in CG45 and CG6, and the next link of the Lemma 2.19
chain. The design estimates about 1800 Lean lines.

## Existing material (read the signatures; do not edit)

- **CG6** (`Internal/CutGlue/{Leftmost,Parts}*`): `IsMLRep X A`, `IsMRRep X B`, `isMLRep_of_diso`, `isMRRep_of_diso`,
  `existsUnique_leftmostGeodesic`, `parts_spec`, `isBipolar_of_diso`, `exists_rep_of_bipolar`, `isMLRep_oneEdge`,
  `isMRRep_oneEdge`.
  - `IsMLRep` says the right boundary path of `A` is its unique geodesic.
  - `IsMRRep` says the left boundary path of `B` is a geodesic.
- **CG45** (`Restrict*`, `Pieces*`): the reverse direction. `isOuter_cutLeft_iff` and the counting argument for χ,
  `χ₁ + χ₂ = 2 + c₁ + c₂`, are a good mirror image for the glue's Euler count.
- **K2** (`Internal/Maps/FaceShape*`): `outer_shape`. The outer face of a bipolar map is the UL-run followed by the
  LR-run.
- **K4b** (`Internal/KMSW/Glue*`): a worked example of gluing new darts onto a map via `D ⊕ Fin k` and a `formPerm`
  splice. Different objects, but the same Lean techniques.
- **DLQG1** `PlanarPathGlue*` (pattern only; AUTO-21 allows porting with attribution, generalized from degree 3).
- **Frozen**: `Frozen/Maps/{IsBipolar,leftLen,rightLen,DIso,Rep}` and DLQG1 `DirectedMapWithMissing`, `CombinatorialMap`.

## Deliverables (names indicative; rule 12)

1. **The glued map.** For `A : DirectedMapWithMissing (Fin NA)` with `IsBipolar A`, `IsMLRep X A`, `leftLen A = ℓ`,
   `rightLen A = h`, and `B` with `IsBipolar B`, `IsMRRep X B`, `leftLen B = h`, `rightLen B = r`:
   - **Darts.** `GlueDart := {d // α d ∉ rightPath A} ⊕ {d // d ∉ leftPath B}`, with seam identification position by
     position and orientations respected.
   - **Structure.** `edgeInv`, `tail` and `rot`. At each seam vertex, `rot` merges the rotation cycle of `A` with that of
     `B` at the seam darts.
   - **Outer dart.** Taken from the UL-run of `A` followed by the reversed LR-run of `B`.

   Then transport the result to `Fin N` with `N = NA + NB − 2h` (or whatever the count is) by `Fintype.equivFin`, as a
   `Rep`.
2. **Bipolarity.**
   - Connected.
   - Euler characteristic: `V = V_A + V_B − (h+1)`, `E = E_A + E_B − h`, `F = F_A + F_B − 1`, so `χ = χ_A + χ_B − 2 = 2`.
     Use the upper bound `eulerChar_le_two_of_isConnected` where a lower bound by counting is easier.
   - Acyclic, via the potential argument in design S13.
   - Unique source and sink, on the outer face.
   - `leftLen = ℓ` and `rightLen = r`.
3. **`glue_congr`.** `DIso A A₂ → DIso B B₂ → Nonempty (DIso (glue A B) (glue A₂ B₂))`. This makes the class-level map
   `Phi` well defined in CG10.
4. **Non-vacuity.** Gluing two one-edge maps gives the digon: a bipolar map with 2 edges, `leftLen = rightLen = 1`, and
   `h = 1`.

CG8 (the seam is the leftmost geodesic of the glue) and CG9 (the inverse laws) come later. Record any facts you prove
about how `rot` and `faceSucc` of the glue act on the seam, so CG8 and CG9 can use them.

## Testing, placement and validation

- **Testing.** Check the splice and the counts numerically first, with `tools/ref/geodesic.py` (the design's oracle glues
  13,373 pairs) or a probe.
- **Placement.**
  - New modules `BipolarBusemann/Internal/CutGlue/Seam*.lean`. Use the prefix `Seam` to avoid any clash with
    `Internal/KMSW/Glue*`, and namespace everything under `BipolarBusemann.CutGlue`.
  - At most 1500 lines per file, each with a module header.
  - Report anything ported.
  - Never import a DRAFT_SORRY anchor or any provider.
- **Validation.**
  - `lake build` per module.
  - `#print axioms` in a probe, deleted afterwards.
  - Grep for forbidden constructs.
  - Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/CutGlue/Seam*.lean` and `.lake/probes/cg7/`. A design worker is reading the repository.

## Stop condition and report

Stop when 1–4 are proved, or after 4 hours. Partial landings are useful in the order 1, 2, 3.

Report:
- files, signatures and approach;
- commands and their outputs;
- axioms;
- what you ported;
- the seam facts recorded for CG8 and CG9.
