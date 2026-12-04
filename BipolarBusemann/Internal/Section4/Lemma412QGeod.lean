module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod
public import BipolarBusemann.Internal.Section4.BdDictFinal2
public import BipolarBusemann.Internal.Section4.BdDictG1
public import BipolarBusemann.Internal.Section4.CoalMainY
public import BipolarBusemann.Frozen.Quadrant.qGeodY

/-!
# `HQuadCompare` (packet T6bF-2), part 2: the `y`-geodesics of `M_{0,∞}` and of the quadrant `M̂_{0,∞}`

`ae_qGeodY_hat`: almost surely, for every `j`, the vertex `y_j` of `M̂_{0,∞}` is a reachable vertex `a` of the
quadrant map, `y_j` of `M_{0,∞}` is its image `hatToHalf0 a`, and the q-most geodesic from `y_j` in `M_{0,∞}` is the
image `hatEdgeId ξ 0 ∘ q` of the q-most geodesic `q` from `a` in the quadrant (C3a with the barrier equality and
no-leak).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory

/-- **The `y`-geodesics of `M_{0,∞}` are the images of those of the quadrant `M̂_{0,∞}`.** -/
theorem ae_qGeodY_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ j : ℕ, ∃ (a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))) (q : ℕ → ℕ),
      HatReach ξ 0 a ∧ HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 ∧
      yVtx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) j = some a.1 ∧
      yVtx (shiftSeq ξ 0) j = some (hatToHalf0 ξ 0 a).1 ∧
      IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q ∧
      qGeodY left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) j = some q ∧
      qGeodY left X (shiftSeq ξ 0) j = some (fun i => hatEdgeId ξ 0 (q i)) := by
  filter_upwards [cmpCtx_zero_ae W, ae_qmost_hat_zero W X left, ae_hat_hasOut_used_zero W,
    ae_beadGood_hat_zero W] with ξ hc hq hho hbg j
  set a0 := usedEnd ξ 0 0 false with ha0def
  have ha0 : HatReach ξ 0 a0 := hatReach_root hc
  have hout : ∀ i, HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i true) :=
    fun i => hho (usedEnd ξ 0 i true)
  obtain ⟨a, ha, ht, h1, h2⟩ := leftVtx_hat_half hc hout a0 ha0 (hho a0) j
  have hx0 : (hatToHalf0 ξ 0 a0).1 = endId (shiftSeq ξ 0) 0 false := by
    have hj : jdict (shiftSeq ξ ((0 : ℕ) : ℤ)) 0 = 0 := by simp [jdict]
    rw [hatToHalf0_endId hc a0 0 false rfl, hj, Nat.add_zero]
  have hyH : yVtx (shiftSeq ξ 0) j = some (hatToHalf0 ξ 0 a).1 := by
    unfold yVtx; rw [← hx0]; exact h2
  have hyQ : yVtx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) j = some a.1 := by
    unfold yVtx; exact h1
  have hex : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q := hq a.1
  have hB := barrier_hat_eq hc hout left a ha ht
  have hex' := existsUnique_half_of_hat hc left X a ha hB
    (noLeak_hat_of_barrier hc hbg left X a hB) hex
  obtain ⟨q, hqq, -⟩ := id hex
  have hp := isQMost_hat_to_half_of_barrier hc left X a ha hB q hqq
  refine ⟨a, q, ha, ht, hyQ, hyH, hqq, ?_, ?_⟩
  · unfold qGeodY
    rw [hyQ]
    exact qGeodFrom_eq_some_of_unique hex hqq
  · unfold qGeodY
    rw [hyH]
    exact qGeodFrom_eq_some_of_unique hex' hp

end BipolarBusemann.Internal.Section4

end
