module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.CompareAe

/-!
# No leak (packet BD-G2), part 4: the quadrant walks `Ẑ` are good, almost surely

`noLeak_hat_of_barrier` needs `BeadGood ẑ` (`L̂ ≥ 0` and infinitely many cut times) for the quadrant walk
`ẑ = Zhat (shiftSeq ξ n)`.  This is an almost sure property of a quadrant law (`ae_beadGood`), transferred to
`ξ` exactly as `ae_qmost_hat_zero` / `ae_qmost_hat_tau` transfer Lemma 3.6:

* `ae_beadGood_hat_zero`: `n = 0`;
* `ae_beadGood_hat_tau`: `n = τ_k`, all `k ∈ ℤ`;
* `ae_noLeak_hat_tau_of_barrier`, `ae_noLeak_hat_zero_of_barrier`: the no-leak statement, almost surely, still
  conditional on the barrier equality (G1).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant

/-- Almost surely, the quadrant walk of `M̂_{0,∞}` is good. -/
theorem ae_beadGood_hat_zero (W : Weights) : ∀ᵐ ξ ∂W.lawZ, BeadGood (Zhat (shiftSeq ξ 0)) :=
  ae_of_ae_map (zl_aemeasurable_Zhat_shift W) (ae_beadGood W (zl_br1_isQuadrantLaw W))

/-- Almost surely, for every `k ∈ ℤ` and `n` with `τ_k = n`, the quadrant walk of `M̂_{n,∞}` is good. -/
theorem ae_beadGood_hat_tau (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      BeadGood (Zhat (shiftSeq ξ (n : ℤ))) := by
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
  have h := ae_beadGood W (law_hat_tau_isQuadrantLaw W k)
  have h' := ae_of_ae_map hae h
  filter_upwards [h'] with ξ hξ n hn
  have : (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ) = (n : ℤ) := by simp [hn]
  have hξ' := hξ
  simp only [hf] at hξ'
  rw [this] at hξ'
  exact hξ'

/-- **No leak at the times `τ_k`, almost surely**, conditional on the barrier equality (G1). -/
theorem ae_noLeak_hat_tau_of_barrier (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ (left : Bool) (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))),
        barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
          hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1 →
        ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
          ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
            hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
              (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
            e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
              (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left) := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W] with ξ hc hg k n hn left X a hB
  exact noLeak_hat_of_barrier (hc k n hn) (hg k n hn) left X a hB

/-- **No leak at `n = 0`, almost surely**, conditional on the barrier equality (G1). -/
theorem ae_noLeak_hat_zero_of_barrier (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (left : Bool) (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))),
      barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ 0 a).1 =
        hatEdgeId ξ 0 '' barEdges left (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 →
      ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q →
        ∀ e, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e →
          hatEdgeId ξ 0 e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ 0 '' Set.range q)
            (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ 0 a).1) (!left) →
          e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (Set.range q)
            (barEdges left (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1) (!left) := by
  filter_upwards [cmpCtx_zero_ae W, ae_beadGood_hat_zero W] with ξ hc hg left X a hB
  have hg' : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) := by
    rw [Nat.cast_zero]; exact hg
  exact noLeak_hat_of_barrier hc hg' left X a hB

end BipolarBusemann.Internal.Section4

end
