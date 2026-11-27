/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseRange
public import BipolarBusemann.Internal.CutGlue.PartsSome

/-!
# `cut ∘ glue = id` (packet CG9, part 2)

For `A : Rep nA ℓ h` of class `ML` and `B : Rep nB h r` of class `MR` (for the extremal problem `X`),
the left and right parts of the class of the glue `glueRep A B` are the classes of `A` and of `B`:

* `leftPart_glueRep`: `leftPart? X ⟦glueRep A B⟧ = some ⟦A⟧`;
* `rightPart_glueRep`: `rightPart? X ⟦glueRep A B⟧ = some ⟦B⟧`;
* `geodLen_glueRep`: `geodLen? X ⟦glueRep A B⟧ = some h`.

The leftmost geodesic of the glue is the seam (CG8), the closed left side of the seam is the image
of the darts of `A` and the first return of the rotation to it is the rotation of `A` (CG7).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

variable {nA nB ℓ h r : ℕ}

/-- **CG9 (a), left.** `leftPart? X ⟦glueRep A B⟧ = some ⟦A⟧`. -/
theorem leftPart_glueRep (X : XDPKind) (A : Rep nA ℓ h) (B : Rep nB h r)
    (hA : IsMLRep X A.1) (hB : IsMRRep X B.1) :
    leftPart? X (Quotient.mk (isoSetoid (nA + nB - h) ℓ r) (glueRep A B)) =
      some ⟨nA, ℓ, h, Quotient.mk (isoSetoid nA ℓ h) A⟩ := by
  have hBG : IsBipolar (relabelG (glueEquiv A B) (glueCfg A B).glueMap) := (glueCfg A B).isBipolar_glueFin (glueEquiv A B)
  have hleft := (glueCfg A B).isLeftmostGeodesic_seamG (glueEquiv A B) A.2.1 B.2.1 hA hB
  obtain ⟨s0, hs0, -⟩ := hBG.exists_source
  obtain ⟨t0, ht0, -⟩ := hBG.exists_sink
  have hSS := geod_isSSPath hBG hs0 ht0 hleft.1
  refine (leftPart?_eq_some_iff X (glueRep A B) _).mpr ?_
  refine ⟨⟨(glueCfg A B).seamG (glueEquiv A B), hleft, 2 * nA, A.1, (glueCfg A B).embA (glueEquiv A B), (glueCfg A B).isRestriction_A (glueEquiv A B),
    (glueCfg A B).range_embA_eq (glueEquiv A B) hSS hBG, (glueCfg A B).mark_A (glueEquiv A B), A, rfl, ⟨drefl _⟩⟩, ?_⟩
  rintro ⟨n, l, r', q⟩ ⟨P', hP', N'', M'', ι'', hR'', hr'', hm'', M3, hy, ⟨hd⟩⟩
  have hPe : P' = (glueCfg A B).seamG (glueEquiv A B) := leftmost_unique hBG hP' hleft
  subst hPe
  obtain ⟨hdiso⟩ := cutLeft_diso hBG hSS ((glueCfg A B).isRestriction_A (glueEquiv A B)) ((glueCfg A B).range_embA_eq (glueEquiv A B) hSS hBG)
    ((glueCfg A B).mark_A (glueEquiv A B)) hR'' hr'' hm''
  have hy' : q = Quotient.mk (isoSetoid n l r') M3 := hy
  have := mall_eq_of_diso M3 A (dtrans hd (dsymm hdiso))
  rw [hy']
  exact this

/-- **CG9 (a), right.** `rightPart? X ⟦glueRep A B⟧ = some ⟦B⟧`. -/
theorem rightPart_glueRep (X : XDPKind) (A : Rep nA ℓ h) (B : Rep nB h r)
    (hA : IsMLRep X A.1) (hB : IsMRRep X B.1) :
    rightPart? X (Quotient.mk (isoSetoid (nA + nB - h) ℓ r) (glueRep A B)) =
      some ⟨nB, h, r, Quotient.mk (isoSetoid nB h r) B⟩ := by
  have hBG : IsBipolar (relabelG (glueEquiv A B) (glueCfg A B).glueMap) := (glueCfg A B).isBipolar_glueFin (glueEquiv A B)
  have hleft := (glueCfg A B).isLeftmostGeodesic_seamG (glueEquiv A B) A.2.1 B.2.1 hA hB
  obtain ⟨s0, hs0, -⟩ := hBG.exists_source
  obtain ⟨t0, ht0, -⟩ := hBG.exists_sink
  have hSS := geod_isSSPath hBG hs0 ht0 hleft.1
  refine (rightPart?_eq_some_iff X (glueRep A B) _).mpr ?_
  refine ⟨⟨(glueCfg A B).seamG (glueEquiv A B), hleft, 2 * nB, B.1, (glueCfg A B).embB (glueEquiv A B), (glueCfg A B).isRestriction_B (glueEquiv A B),
    (glueCfg A B).range_embB_eq (glueEquiv A B) hSS hBG, (glueCfg A B).mark_B (glueEquiv A B), B, rfl, ⟨drefl _⟩⟩, ?_⟩
  rintro ⟨n, l, r', q⟩ ⟨P', hP', N'', M'', ι'', hR'', hr'', hm'', M3, hy, ⟨hd⟩⟩
  have hPe : P' = (glueCfg A B).seamG (glueEquiv A B) := leftmost_unique hBG hP' hleft
  subst hPe
  obtain ⟨hdiso⟩ := cutRight_diso hBG hSS ((glueCfg A B).isRestriction_B (glueEquiv A B)) ((glueCfg A B).range_embB_eq (glueEquiv A B) hSS hBG)
    ((glueCfg A B).mark_B (glueEquiv A B)) hR'' hr'' hm''
  have hy' : q = Quotient.mk (isoSetoid n l r') M3 := hy
  have := mall_eq_of_diso M3 B (dtrans hd (dsymm hdiso))
  rw [hy']
  exact this

/-- The geodesic length of the glue is `h`. -/
theorem geodLen_glueRep (X : XDPKind) (A : Rep nA ℓ h) (B : Rep nB h r)
    (hA : IsMLRep X A.1) (hB : IsMRRep X B.1) :
    geodLen? X (Quotient.mk (isoSetoid (nA + nB - h) ℓ r) (glueRep A B)) = some h := by
  have hgeo := (glueCfg A B).isXDPGeodesic_seamG (glueEquiv A B) X A.2.1 B.2.1 hA hB
  have hlen := (glueCfg A B).length_seamG (glueEquiv A B)
  have hh : (glueCfg A B).h = h := (glueCfg_spec A B).2.1
  refine (geodLen?_eq_some_iff X (glueRep A B) h).mpr ?_
  refine ⟨⟨(glueCfg A B).seamG (glueEquiv A B), hgeo, by rw [hlen, hh]⟩, ?_⟩
  rintro k ⟨Q, hQ, rfl⟩
  rw [isXDPGeodesic_length_eq ((glueCfg A B).isBipolar_glueFin (glueEquiv A B)) hQ hgeo, hlen, hh]

end CutGlue

end BipolarBusemann

end
