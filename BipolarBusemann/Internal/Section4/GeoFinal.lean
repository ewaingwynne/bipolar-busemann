module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoCmp
public import BipolarBusemann.Internal.Section4.GeoAe

/-!
# GEO-D, part 6: `geo_past`

`geo_past`: for a mirror isomorphism with face map, every edge of `M̂'_{τ₁,∞}(ξ)` is in the past of `η`
(`tm t ≤ 0`) or is an edge of `β̄_0^R`.  The Jordan fact for `ι(β^L_{τ₁}) ∪ ι(β_{τ₁})` is the
transport (through the face map) of the Jordan fact for `β^L_{τ₁} ∪ β_{τ₁}`.
-/

@[expose] public section

namespace BipolarBusemann

open MeasureTheory Internal.Section4 Internal.LocalLimit.Ball

variable {ξ η : ℤ → Step}

/-- The Jordan fact transports through the mirror face map. -/
theorem jordan_mirror (hξ : VertexExh ξ) (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I) (n : ℤ)
    (hJ : Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))) :
    Disjoint (LeftFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n)))
      (RightFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n))) := by
  rw [← F.image_hatFaces' hξ n, ← F.image_hatFaces hξ n]
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨b, hb, rfl⟩ ⟨a, ha, hab⟩
  have hbF := MirrorFaceMap.rightFaces_subset (ξ := ξ) _ hb
  have haF := MirrorFaceMap.leftFaces_subset (ξ := ξ) _ ha
  have : a = b := F.fm_bij.injOn haF hbF hab
  subst this
  exact Set.disjoint_left.mp hJ ha hb

/-- **GEO-3 (past).**  `M̂'_{τ₁,∞}(ξ)` lies in the past of `η`, apart from the edges `β̄_0^R`. -/
theorem geo_past (hRξ : PlaneReg ξ) (hRη : PlaneReg η) (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I)
    (hJ : ∀ n : ℤ, Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)))
    (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    ∀ t ∈ hatEdges' ξ (tau1Z ξ), I.tm t ≤ 0 ∨ ∃ k : ℕ+, betaR η 0 k = some (I.tm t) := by
  obtain ⟨h1, -⟩ := geo_root hRξ.osc hRη.osc I hτ hτ'
  have hglue : (Quot.mk (Glue η) (I.tm (tau1Z ξ), false) : Vtx η) = Quot.mk (Glue η) (0, true) :=
    leftOutPlane_vtx h1
  have hexR := rightIn_exists_of_mirror hRξ.osc I
  have hJη := jordan_mirror hRξ.exh I F (tau1Z ξ) (hJ _)
  have hcmp : GeoCmp η (I.tm (tau1Z ξ)) :=
    geoCmp_of_jordan hRη.osc hRη.exh hRη.acyc (I.tm (tau1Z ξ)) hexR (hRη.sub 0) hglue hJη
  exact geo_past_of_cmp hRξ hRη I F (tau1Z ξ) hcmp

/-- **GEO-3, almost surely.** -/
theorem ae_geo_past (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (F : MirrorFaceMap I),
      ∀ t ∈ hatEdges' ξ (tau1Z ξ),
        I.tm t ≤ 0 ∨ ∃ k : ℕ+, betaR (Transport.Psi ξ) 0 k = some (I.tm t) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W,
    jordan_ae W] with ξ hR hR' hτ hτ' hJ I F
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  exact geo_past hR hR' I F hJ h1 hτ'

end BipolarBusemann

end
