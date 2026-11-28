module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictG1
public import BipolarBusemann.Internal.Section4.BdCoreRootCore

/-!
# G1 (packet BD-CORE, root closure): the barrier equality for both `left` values

`barrier_hat_eq_right` is the case `left = true` (rightmost paths); with `barrier_hat_eq_left` it gives
`barrier_hat_eq` for every `a` with `HatReach ξ n a`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- One step of the rightmost path: the next vertex is reachable and corresponds. -/
theorem bd_right_step_half (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∃ (j : ℕ) (a' : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))),
      rightOutHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) true = some a'.1 ∧
      HatReach ξ n a' ∧ HasOut (Zhat (shiftSeq ξ (n : ℤ))) a'.1 ∧
      rightOutHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
        some (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j)) ∧
      edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j)) true =
        some (hatToHalf0 ξ n a').1 := by
  obtain ⟨e, he1, he2⟩ := rightOut_hat_half hc a ha ht
  obtain ⟨⟨j, hj⟩, htail⟩ := rightOutHalf_spec _ he1
  subst hj
  have hk : endId (Zhat (shiftSeq ξ (n : ℤ))) j false = a.1 := by
    rw [edgeEnd_lamId] at htail; exact Option.some.inj htail
  refine ⟨j, usedEnd ξ n j true, he1, by rw [edgeEnd_lamId]; rfl, hatReach_head hc ha hk, hout j, ?_, ?_⟩
  · rw [hatEdgeId_lam] at he2; exact he2
  · rw [edgeEnd_lamId, hatToHalf0_endId hc (usedEnd ξ n j true) j true rfl]; rfl

/-- The rightmost paths agree, edge by edge. -/
theorem bd_rightPath_hat_half (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true)) :
    ∀ (m : ℕ) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))), HatReach ξ n a →
      HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1 →
      ∃ e, rightPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m a.1 = some e ∧
        rightPathHalf (shiftSeq ξ 0) m (hatToHalf0 ξ n a).1 = some (hatEdgeId ξ n e) := by
  intro m
  induction m with
  | zero =>
    intro a ha ht
    obtain ⟨e, h1, h2⟩ := rightOut_hat_half hc a ha ht
    exact ⟨e, h1, h2⟩
  | succ m ih =>
    intro a ha ht
    obtain ⟨j, a', e1, e2, ha', ht', e3, e4⟩ := bd_right_step_half hc hout a ha ht
    obtain ⟨e, h1, h2⟩ := ih a' ha' ht'
    refine ⟨e, ?_, ?_⟩
    · simp only [rightPathHalf, e1]; show (edgeEnd _ _ true).bind _ = _; rw [e2]; exact h1
    · simp only [rightPathHalf, e3]; show (edgeEnd _ _ true).bind _ = _; rw [e4]; exact h2

/-- **G1, left case.**  The rightmost-path barrier of `M_{0,∞}` is the image of that of `M(ẑ)`: the case
`left = false` of `barrier_hat_eq`. -/
theorem barrier_hat_eq_right (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    barEdges true (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges true (Zhat (shiftSeq ξ (n : ℤ))) a.1 := by
  ext e0
  simp only [barEdges, if_true, rightPathEdgesHalf, Set.mem_setOf_eq,
    Set.mem_image]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨e, h1, h2⟩ := bd_rightPath_hat_half hc hout m a ha ht
    rw [h2] at hm
    exact ⟨e, ⟨m, h1⟩, Option.some.inj hm⟩
  · rintro ⟨e, ⟨m, hm⟩, rfl⟩
    obtain ⟨e', h1, h2⟩ := bd_rightPath_hat_half hc hout m a ha ht
    rw [h1] at hm
    rw [← Option.some.inj hm]
    exact ⟨m, h2⟩

/-- **G1.**  The barrier of `M_{0,∞}` from `a` is the image of the barrier of `M(ẑ)`. -/
theorem barrier_hat_eq (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (left : Bool) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1 := by
  cases left
  · exact barrier_hat_eq_left hc hout a ha ht
  · exact barrier_hat_eq_right hc hout a ha ht

end BipolarBusemann.Internal.Section4

end
