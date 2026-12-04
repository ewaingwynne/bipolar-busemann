module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412RDict
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod
public import BipolarBusemann.Internal.Section4.BdDictG1
public import BipolarBusemann.Internal.Section4.CoalMainY

/-!
# `HGReindex` (packet T6bF-2), part R3: the geodesics from the east vertices

At `n = τ_1`, for every `j ≥ 0` the vertex `x̂_j` of the quadrant `M̂_{n,∞}` is a reachable vertex `a`, `x_{j+1}` of
`M_{0,∞}` is `hatToHalf0 a`, and the q-most geodesic from `x_{j+1}` in `M_{0,∞}` is the image `ι ∘ q̂` of the
q-most geodesic `q̂` from `x̂_j` in the quadrant (C3a with the barrier equality and no-leak):
`ae_qGeod_hat_east`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

theorem ae_qGeod_hat_east (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) 1 = some n → ∀ j : ℕ,
      ∃ (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (q : ℕ → ℕ),
        HatReach ξ n a ∧ HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1 ∧
        xk (Zhat (shiftSeq ξ (n : ℤ))) (j : ℤ) = some a.1 ∧
        xk (shiftSeq ξ 0) ((j : ℤ) + 1) = some (hatToHalf0 ξ n a).1 ∧
        IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q ∧
        qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) (j : ℤ) = some q ∧
        qGeod left X (shiftSeq ξ 0) ((j : ℤ) + 1) = some (fun i => hatEdgeId ξ n (q i)) := by
  filter_upwards [cmpCtx_ae W, ae_qmost_hat_tau W X left, ae_hat_hasOut_used_tau W,
    ae_beadGood_hat_tau W] with ξ hcmp hq hho hbg n hn j
  have hc := hcmp 1 n hn
  have hn' : n = eta (shiftSeq ξ 0) 1 :=
    Option.some.inj (hn.symm.trans (tauK_pos (hR_of_oscZ hc.hO) 1))
  obtain ⟨a, ha, hxa, hxM⟩ := hat_east_dict hc hn' j
  have hex : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q := hq 1 n hn a.1
  have hB := barrier_hat_eq hc (fun i => hho 1 n hn (usedEnd ξ n i true)) left a ha (hho 1 n hn a)
  have hex' := existsUnique_half_of_hat hc left X a ha hB
    (noLeak_hat_of_barrier hc (hbg 1 n hn) left X a hB) hex
  obtain ⟨q, hqq, -⟩ := id hex
  have hp := isQMost_hat_to_half_of_barrier hc left X a ha hB q hqq
  refine ⟨a, q, ha, hho 1 n hn a, hxa, hxM, hqq, ?_, ?_⟩
  · unfold qGeod
    rw [hxa]
    exact qGeodFrom_eq_some_of_unique hex hqq
  · unfold qGeod
    rw [hxM]
    exact qGeodFrom_eq_some_of_unique hex' hp

end BipolarBusemann.Internal.Section4

end
