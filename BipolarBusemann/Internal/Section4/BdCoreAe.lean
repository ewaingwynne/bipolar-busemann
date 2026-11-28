module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareAe
public import BipolarBusemann.Internal.Section4.BdCoreHat
public import BipolarBusemann.Internal.Quadrant.StructureG0

/-!
# Out-edges at the heads of the quadrant map (packet BD-CORE)

`ae_hat_hasOut`: almost surely, for every `k` and `n = τ_k`, every head `endId ẑ i true` of the quadrant map
`ẑ = Zhat (shiftSeq ξ n)` has an out-edge (`StructureG0.ae_no_sink`, transported along `law_hat_tau`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

theorem ae_hat_hasOut_zero (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ i : ℕ,
    HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i true) := by
  have h := ae_no_sink W (zl_br1_isQuadrantLaw W)
  have h' := ae_of_ae_map (zl_aemeasurable_Zhat_shift W) h
  filter_upwards [h'] with ξ hξ i
  exact hξ _ ⟨i, canon_endId_lt i i le_rfl true⟩

theorem ae_hat_hasOut (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n →
      ∀ i : ℕ, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true) := by
  rw [ae_all_iff]
  intro k
  set f : (ℤ → Step) → ℕ → Step :=
    fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ)) with hf
  have hae : AEMeasurable f W.lawZ := by
    have hτ := isCoordStoppingTime_tauStop k
    have hgood : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ (tauZ ξ k)) :=
      (ae_all_shift W (zl_ae_goodSeq W)).mono fun ξ h => h _
    have e : f =ᵐ[W.lawZ]
        fun ξ => (fun ζ => ZlZhatT (shiftN (tauStop k ζ).toNat ζ)) (shiftSeq ξ 0) := by
      filter_upwards [hgood, ae_shiftSeq_tauZ W k] with ξ hg hs
      show Zhat (shiftSeq ξ (tauZ ξ k)) = ZlZhatT (shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0))
      rw [← hs]
      simp [ZlZhatT, hg]
    have hm : Measurable fun ζ : ℕ → Step => ZlZhatT (shiftN (tauStop k ζ).toNat ζ) :=
      (zl_measurable_ZhatT W).comp (measurable_shiftTau hτ)
    exact (hm.comp zl_measurable_shift0).aemeasurable.congr e.symm
  have h := ae_no_sink W (law_hat_tau_isQuadrantLaw W k)
  have h' := ae_of_ae_map hae h
  filter_upwards [h'] with ξ hξ n hn i
  have : (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ) = (n : ℤ) := by simp [hn]
  have hξ' := hξ
  simp only [hf] at hξ'
  rw [this] at hξ'
  exact hξ' _ ⟨i, canon_endId_lt i i le_rfl true⟩

end BipolarBusemann.Internal.Section4

end
