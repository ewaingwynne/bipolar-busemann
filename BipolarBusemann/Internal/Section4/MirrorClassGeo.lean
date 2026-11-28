module

public import Mathlib
public import BipolarBusemann.Internal.Section4.MirrorClassMain
public import BipolarBusemann.Internal.Section4.GeoAe
public import BipolarBusemann.Internal.Section4.HLinkMain

/-!
# The mirrored class identity of `hatMap` at `τ₁` (packet T3b, GEOm corollary)

`ae_geo_class_plane`: almost surely there is a mirror plane isomorphism `I` of `ξ` and `Psi ξ` such that
`ι(λ_{τ₁})` is the leftmost out-edge of `x̄₁` (`GEO-1`), and the plane sub-map of `Psi ξ` on `M̂_{τ̄₁,∞}(Psi ξ)`
rooted at `λ_{I.tm τ₁}` is the mirror image of `hatMap (shiftSeq ξ τ₁)`.  Rewriting the root as the leftmost
out-edge of the vertex `x̄₁` of the half-plane `shiftSeq (Psi ξ) τ̄₁` is the remaining (half-plane) step of `geo_class`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Internal.Section4 Internal.LocalLimit.Exhaust Internal.LocalLimit.Ball

theorem ae_geo_class_plane (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ),
      leftOutPlane (Transport.Psi ξ) 0 true = some (I.tm (tau1Z ξ)) ∧
      planeSubBall (Transport.Psi ξ) (hatEdges (Transport.Psi ξ) (tau1Z (Transport.Psi ξ))) ∅
          (I.tm (tau1Z ξ)) = (hatMap (shiftSeq ξ (tau1Z ξ))).map LocalMap.mirror := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [ae_mirrorWindows W, ae_geo_root_quad W, bh_hatMap W,
    Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hW hRQ hbh hV hiso hVΨ
  obtain ⟨I, -, htm, htm'⟩ := hW
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  obtain ⟨⟨hl, -⟩, hq⟩ := hRQ I
  refine ⟨I, hl, ?_⟩
  have := planeSubBall_mirror hV hVΨ hx hiso I.tm htm htm' (hatEdges ξ (tau1Z ξ)) ∅ (tau1Z ξ)
  rw [Set.image_empty, hq] at this
  rw [this, hbh]

end BipolarBusemann

end
