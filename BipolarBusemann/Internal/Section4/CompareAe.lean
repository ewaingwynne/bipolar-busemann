module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Frozen.Anchors.lemma_3_6

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 5: the quadrant side, almost surely

The sealed `lemma_3_6` applied to the quadrant walk `Ẑ` of `M_{n,∞}`, at `n = 0` and at the random times
`n = τ_k` (law `law_hat_tau`, `zl_br1_isQuadrantLaw`).  The transfer from the law of `Ẑ ∘ shift` back to the walk
`ξ` needs `AEMeasurable`; it follows from the fact that the pushforward measure is a probability measure.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Infrastructure.Walk

/-- **Lemma 3.6 for `M̂_{0,∞}`, almost surely.** -/
theorem ae_qmost_hat_zero (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ x : HalfPlane (Zhat (shiftSeq ξ 0)),
      ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp (Zhat (shiftSeq ξ 0)) x p := by
  have h := lemma_3_6 W _ (zl_br1_isQuadrantLaw W) xdp left
  exact ae_of_ae_map (zl_aemeasurable_Zhat_shift W) h

/-- **Lemma 3.6 for `M̂_{τ_k,∞}`, almost surely.**  Almost surely, for every `k ∈ ℤ` and every `n` with `τ_k = n`,
every vertex of the quadrant map of `Ẑ` has a unique q-most geodesic. -/
theorem ae_qmost_hat_tau (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ x : HalfPlane (Zhat (shiftSeq ξ (n : ℤ))),
        ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp (Zhat (shiftSeq ξ (n : ℤ))) x p := by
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
  have h := lemma_3_6 W _ (law_hat_tau_isQuadrantLaw W k) xdp left
  have h' := ae_of_ae_map hae h
  filter_upwards [h'] with ξ hξ n hn x
  have : (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ) = (n : ℤ) := by simp [hn]
  have hξ' := hξ
  simp only [hf] at hξ'
  rw [this] at hξ'
  exact hξ' x

end BipolarBusemann.Internal.Section4

end
