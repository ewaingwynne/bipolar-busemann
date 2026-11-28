module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictG1

/-!
# LB (packet BD-CORE): the left boundary of the quadrant is the leftmost path of `M_{0,∞}`

`ae_lb_y` / `ae_lb_z`: the vertices `y_k` (resp. `z_k`) of `M_{0,∞}` are the images of the vertices `y_k` of the
quadrant map `ẑ` of `M̂_{0,∞}` (resp. `M̂_{τ_{-1},∞}`), and these are reachable.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory

theorem ae_lb_y (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ,
    ∃ a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))), HatReach ξ 0 a ∧
      yVtx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k = some a.1 ∧
      yVtx (shiftSeq ξ 0) k = some (hatToHalf0 ξ 0 a).1 := by
  filter_upwards [cmpCtx_zero_ae W, ae_hat_hasOut_zero W] with ξ hc hout k
  have ha0 := hatReach_root hc
  obtain ⟨a', ha', -, h1, h2⟩ := leftVtx_hat_half hc hout (usedEnd ξ 0 0 false) ha0 ⟨0, rfl⟩ k
  refine ⟨a', ha', h1, ?_⟩
  have e := hatToHalf0_endId hc (usedEnd ξ 0 0 false) 0 false rfl
  rw [jdict_zero, add_zero] at e
  unfold yVtx
  rw [← e]
  exact h2

theorem ae_lb_z (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) (-1) = some n → ∀ k : ℕ,
    ∃ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a ∧
      yVtx (Zhat (shiftSeq ξ (n : ℤ))) k = some a.1 ∧
      zVtx (shiftSeq ξ 0) k = some (hatToHalf0 ξ n a).1 := by
  filter_upwards [cmpCtx_ae W, ae_hat_hasOut W] with ξ hcmp hhas n hn k
  have hc := hcmp (-1) n hn
  have hout := hhas (-1) n hn
  have ha0 := hatReach_root hc
  obtain ⟨a', ha', -, h1, h2⟩ := leftVtx_hat_half hc hout (usedEnd ξ n 0 false) ha0 ⟨0, rfl⟩ k
  refine ⟨a', ha', h1, ?_⟩
  have e := hatToHalf0_endId hc (usedEnd ξ n 0 false) 0 false rfl
  rw [jdict_zero, add_zero] at e
  obtain ⟨v', hv', hnv, -⟩ := tauK_spec hn
  have hx : xWest (shiftSeq ξ 0) 1 = some (endId (shiftSeq ξ 0) n false) := by
    rw [hnv]; simpa [xk] using hv'
  unfold zVtx
  rw [hx, ← e]
  exact h2

end BipolarBusemann.Internal.Section4

end
