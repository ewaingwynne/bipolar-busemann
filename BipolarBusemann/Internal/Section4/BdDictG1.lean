module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreHat
public import BipolarBusemann.Internal.Section4.BdCoreAe
public import BipolarBusemann.Internal.Section4.CompareMain

/-!
# G1, left selector (packet BD-CORE): the leftmost paths of `M(ẑ)` and `M_{0,∞}` agree

`leftVtx_hat_half`: the vertices of the leftmost directed path of `M(ẑ)` from a reachable vertex are reachable
and correspond to those of `M_{0,∞}`.  `barrier_hat_eq_left`: the barrier `barEdges false` (the leftmost path
of Definition 3.5) of `M_{0,∞}` is the image of the one of `M(ẑ)` (the case `left = false` of `barrier_hat_eq`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- One step of the leftmost path: the next vertex is reachable and corresponds. -/
theorem bd_left_step (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∃ (j : ℕ) (a' : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))),
      leftOutHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) true = some a'.1 ∧
      HatReach ξ n a' ∧ HasOut (Zhat (shiftSeq ξ (n : ℤ))) a'.1 ∧
      leftOutHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
        some (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j)) ∧
      edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j)) true =
        some (hatToHalf0 ξ n a').1 := by
  obtain ⟨e, he1, he2⟩ := leftOut_hat_half hc a ha ht
  obtain ⟨⟨j, hj⟩, htail⟩ := leftOutHalf_spec _ he1
  subst hj
  have hk : endId (Zhat (shiftSeq ξ (n : ℤ))) j false = a.1 := by
    rw [edgeEnd_lamId] at htail; exact Option.some.inj htail
  refine ⟨j, usedEnd ξ n j true, he1, by rw [edgeEnd_lamId]; rfl, hatReach_head hc ha hk, hout j, ?_, ?_⟩
  · rw [hatEdgeId_lam] at he2; exact he2
  · rw [edgeEnd_lamId, hatToHalf0_endId hc (usedEnd ξ n j true) j true rfl]; rfl

theorem leftVtx_hat_half (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) (k : ℕ) :
    ∃ a' : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a' ∧
      HasOut (Zhat (shiftSeq ξ (n : ℤ))) a'.1 ∧
      leftVtxHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 k = some a'.1 ∧
      leftVtxHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 k = some (hatToHalf0 ξ n a').1 := by
  induction k with
  | zero => exact ⟨a, ha, ht, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a', ha', ht', h1, h2⟩ := ih
    obtain ⟨j, a'', e1, e2, ha'', ht'', e3, e4⟩ := bd_left_step hc hout a' ha' ht'
    refine ⟨a'', ha'', ht'', ?_, ?_⟩
    · simp only [leftVtxHalf, h1]; show (leftOutHalf _ _).bind _ = _; rw [e1]; exact e2
    · simp only [leftVtxHalf, h2]; show (leftOutHalf _ _).bind _ = _; rw [e3]; exact e4

/-- The leftmost paths agree, edge by edge. -/
theorem bd_leftPath_hat_half (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true)) :
    ∀ (m : ℕ) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))), HatReach ξ n a →
      HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1 →
      ∃ e, leftPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m a.1 = some e ∧
        leftPathHalf (shiftSeq ξ 0) m (hatToHalf0 ξ n a).1 = some (hatEdgeId ξ n e) := by
  intro m
  induction m with
  | zero =>
    intro a ha ht
    obtain ⟨e, h1, h2⟩ := leftOut_hat_half hc a ha ht
    exact ⟨e, h1, h2⟩
  | succ m ih =>
    intro a ha ht
    obtain ⟨j, a', e1, e2, ha', ht', e3, e4⟩ := bd_left_step hc hout a ha ht
    obtain ⟨e, h1, h2⟩ := ih a' ha' ht'
    refine ⟨e, ?_, ?_⟩
    · simp only [leftPathHalf, e1]; show (edgeEnd _ _ true).bind _ = _; rw [e2]; exact h1
    · simp only [leftPathHalf, e3]; show (edgeEnd _ _ true).bind _ = _; rw [e4]; exact h2

/-- **G1, left case.**  The leftmost-path barrier of `M_{0,∞}` is the image of that of `M(ẑ)`: the case
`left = false` of `barrier_hat_eq`. -/
theorem barrier_hat_eq_left (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    barEdges false (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges false (Zhat (shiftSeq ξ (n : ℤ))) a.1 := by
  ext e0
  simp only [barEdges, Bool.false_eq_true, ite_false, leftPathEdgesHalf, Set.mem_setOf_eq,
    Set.mem_image]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨e, h1, h2⟩ := bd_leftPath_hat_half hc hout m a ha ht
    rw [h2] at hm
    exact ⟨e, ⟨m, h1⟩, Option.some.inj hm⟩
  · rintro ⟨e, ⟨m, hm⟩, rfl⟩
    obtain ⟨e', h1, h2⟩ := bd_leftPath_hat_half hc hout m a ha ht
    rw [h1] at hm
    rw [← Option.some.inj hm]
    exact ⟨m, h2⟩
