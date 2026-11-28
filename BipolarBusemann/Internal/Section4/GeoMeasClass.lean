module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRoot
public import BipolarBusemann.Internal.Section4.MirrorClassGeo

/-!
# GEOm, part 2: `geo_class` (GEO-4)

Almost surely `hatMap (shiftSeq ξ τ₁)` is the mirror image of `hatMapL (shiftSeq (Ψ ξ) τ̄₁)`.  The plane-level
identity is `ae_geo_class_plane` (T3b); the half-plane rooting step is `bh_hatMapL` at `n = τ̄₁`, where the
root vertex of the half-plane `[τ̄₁, false] = [0, true]` is `x̄₁` (`rightOutPlane η 0 true = τ̄₁`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Internal.Section4

/-- The leftmost out-edge of `[τ̄₁, false]` is the leftmost out-edge of `x̄₁`. -/
theorem betaV_one_of_rightOut {η : ℤ → Step} {m t : ℤ} (hr : rightOutPlane η 0 true = some m)
    (hl : leftOutPlane η 0 true = some t) : betaV η m 1 = some t := by
  have h1 : (Quot.mk (Glue η) (m, false) : Vtx η) = Quot.mk (Glue η) (0, true) := rightOutPlane_vtx hr
  have hg : Glue η (m, false) (0, true) := (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 h1
  have := leftOutPlane_glue η hg
  change leftOutPlane η m false = some t
  rw [this]; exact hl

/-- **GEO-4 (class form).** -/
theorem geo_class (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    hatMap (shiftSeq ξ (tau1Z ξ)) =
      (hatMapL (shiftSeq (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)))).map LocalMap.mirror := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, ∀ (n t : ℤ), betaV (Transport.Psi ξ) n 1 = some t →
      hatMapL (shiftSeq (Transport.Psi ξ) n) =
        planeSubBall (Transport.Psi ξ) (hatEdges (Transport.Psi ξ) n) ∅ t :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact bh_hatMapL W.dual)
  filter_upwards [ae_geo_class_plane W, ae_geo_root_quad W, hΨ] with ξ hcl hRQ hL
  obtain ⟨I, hl, hq⟩ := hcl
  obtain ⟨⟨hl', hr⟩, -⟩ := hRQ I
  have hb := betaV_one_of_rightOut hr hl'
  rw [hL _ _ hb, hq, Option.map_map]
  simp [Function.comp_def, LocalMap.mirror_mirror]

end BipolarBusemann

end
