# Brief CG9b — `glue ∘ cut ≅ id` (packet CG9, part b): a bipolar map is the glue of its two cut pieces

## Goal

Read the design, `review/plans/maps-side-design.md`, §3.3 step S15(b) and §3.7. This packet is the last ingredient of the
class-level bijection `Phi`: injectivity of the parts map. CG8 and CG9(a) are committed, and the previous worker left a
precise reduction and a list of obstacles; both are below.

Statement: let `M` be bipolar, `P` its leftmost XDP geodesic, and `M'` and `M''` its left and right cut pieces, i.e. the
restrictions to `SideDarts M P true/false` with the marked faces of `exists_cutLeft` and `exists_cutRight`. Let `C` be a
`SeamCfg` for `M'` and `M''` (from `exists_cfg`). Then `Nonempty (DIso (relabelG e C.glueMap) M)`. Restate it at the
level of `Rep` and classes, so that CG10 can conclude that `parts` is injective on classes with geodesic length `h`.

## The previous worker's reduction

1. Define `Φ : C.Dart → Fin N` as `ι'` on `A`-darts (`iA`) and `ι''` on `B`-darts (`iB`).
2. **Seam consistency.** `Φ ∘ iA = ι'` and `Φ ∘ iB = ι''` agree on the identified seam darts. This follows from
   `cutLeft_isML`, `cutRight_isMR`, `seamA_eq`, `seamB_eq` and `map_pre`, which give `ι'(seamA) = P = ι''(seamB)`.
3. **Bijectivity of `Φ`.** Use `sideDarts_union` and `sideDarts_inter`: every dart of `M` is on exactly one side, except
   the seam darts, which are identified.
4. **The easy commutations.** `α`, `missing` and `tail` commute with `Φ`.
5. **`φ`/`rot` commutation.** This is the hard part, about 800 lines. It has three cases.
   - **Inner darts.** These are covered by `faceSucc_cutLeft_leftFace` and its right analogue: inner faces keep their
     cycles.
   - **The outer cycle.** The glue's outer cycle `ocyc` is the UL run of `A` followed by the LR run of `B` (CG7
     `phiP_ocyc`). Match it with the outer face of `M`. You need `ι'(aU i)` to equal the i-th dart of `M`'s UL run. Show
     this with an `eq_of_sub`-style argument from `isOuter_cutLeft_iff` (the outer darts of `M'` are `ulDarts ⊔ αP`), and
     do the same for `ι''` and LR. Corners at the source and sink come from `FaceShape.outer_shape`.
   - **Seam darts.** These need the corner orientation at the path vertices: the `rot`-successor of `α p_{j−1}` is
     strictly right, and that of `p_j` is strictly left. Derive both from `side_rot` (CG23/CG45 `PiecesSide`) plus a case
     analysis at outer darts.

   An alternative may be shorter: prove `φ` commutation only, then get `rot = α ∘ φ⁻¹`, the definition
   `rotP = alphaP * phiP⁻¹` in CG7. A `faceSucc`-preserving, `α`-preserving bijection gives a `DIso`; see how CG01 and
   K67 built a `DIso` from `edgeInv` and `faceSucc` (`disoOfPhi` in `Internal/KMSW/Thm25Iso.lean`).
6. **`DIso.outer`.** Use `isOuter_cutLeft_iff`, `isOuter_cutRight_iff` and the outer-run matching from 5.

## Existing material

Read the signatures:
- CG7 `Internal/CutGlue/Seam*`: `iA`, `iB`, `rotP_*`, `phiP_iA_inner`, `phiP_iB_inner`, `phiP_ocyc`, `ocyc`, `isOuter_iff`,
  `isRestriction_A`/`B`, `embA`/`embB`, `relabelG`.
- CG89 `SeamGeod*`, `Inverse*`: `seamA_eq`, `seamB_eq`, `range_embA_eq`, `mark_A`, `leftPart_glueRep`.
- CG6: `cutLeft_isML`, `leftmost_unique`, `mall_eq_of_diso`, `isBipolar_of_diso`.
- CG45: `isOuter_cutLeft_iff`/`Right`, `faceSucc_cutLeft_leftFace`/`Right`, `cutLeft_diso`, `CutSetup`, `PiecesSide`,
  `PiecesRun`.
- CG23: `side_coloring`, `sideDarts_union`/`inter`.
- K2: `outer_shape`.
- K67: `disoOfPhi`.

## Deliverables

1. `glue_cut_diso`: the statement above.
2. The class-level corollary `parts_injective`: two classes with equal `leftPart?`, `rightPart?` and `geodLen?` are equal.
3. A non-vacuity example on a two-edge map.

## Placement and validation

- New modules: `BipolarBusemann/Internal/CutGlue/Inverse{GlueCut,Phi,Outer}*.lean`. Each is at most 1500 lines and has a
  module header, under namespace `BipolarBusemann.CutGlue`.
- Never import a DRAFT_SORRY anchor or any provider.
- Validate with `lake build` per module, `#print axioms` in a probe (delete it afterwards), and a grep for forbidden
  constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/CutGlue/Inverse{GlueCut,Phi,Outer}*.lean`, plus `.lake/probes/cg9b/`. A reviewer is reading
`.lake/probes/r5/`; do not touch it.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. If you stop early, land what builds and name the exact remaining obstacle.

Report: files, signatures, approach, commands and their outputs, axioms.
