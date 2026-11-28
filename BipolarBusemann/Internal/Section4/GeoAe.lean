module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoPast

/-!
# GEO-D, part 4: the almost sure forms

For almost every `ξ`, every mirror isomorphism `I : MirrorPlaneIso ξ (Ψ ξ)` satisfies `geo_root` and
`geo_quad` (the hypotheses `PlaneReg` and `τ₁` finite for `ξ` and `Ψ ξ` hold almost surely), and
`geo_past` holds as soon as the face comparison `GeoCmp` does.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Internal.Section4

theorem ae_tauK_one_psi (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (tauK (shiftSeq (Transport.Psi ξ) 0) 1).isSome := by
  have h : ∀ᵐ η ∂(W.lawZ.map Transport.Psi), (tauK (shiftSeq η 0) 1).isSome := by
    rw [Transport.coup_law]
    filter_upwards [ae_tauK_isSome W.dual] with η hη
    obtain ⟨n, hn⟩ := hη 1
    rw [hn]; rfl
  exact ae_of_ae_map (Transport.aemeasurable_Psi W) h

/-- **GEO-1 and GEO-2, almost surely.** -/
theorem ae_geo_root_quad (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ I : MirrorPlaneIso ξ (Transport.Psi ξ),
      (leftOutPlane (Transport.Psi ξ) 0 true = some (I.tm (tau1Z ξ)) ∧
        rightOutPlane (Transport.Psi ξ) 0 true = some (tau1Z (Transport.Psi ξ))) ∧
      I.tm '' hatEdges ξ (tau1Z ξ) = hatEdges (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W]
    with ξ hR hR' hτ hτ' I
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  exact ⟨geo_root hR.osc hR'.osc I h1 hτ', geo_quad hR hR' I h1 hτ'⟩

end BipolarBusemann

end
