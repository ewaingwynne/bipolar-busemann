module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1East2
public import BipolarBusemann.Internal.Section4.BallDetH2SChain

/-!
# `h1`: the case `β_n(1) = λ'_0` at an east time (packet H1-pre)

Question: can the first edge of the leftmost path `β_n` from the root of `M_{n,∞}` be the first edge `λ'_0` of
`M_{n,∞}` when `n = τ_k` is an east time (`(stageN ζ₀ n).UR = []`)?

**Answer: yes.**  The condition is a property of the walk `ζ' = shiftSeq ξ n` alone (not of `T`):
* if the first step is a face step `ζ' 0 = face x y` with `x ≥ 1`, then `β_n(1) = λ'_0`
  (`leftOutHalf_root_of_face_pos`, `betaE_zero_of_face_pos`): the first face has `x` lower-left stubs, after it the
  root vertex `0` leaves the upper-left boundary and `λ'_0` stays its only outgoing edge, and it is the last edge
  of a recorded right boundary except for its stubs;
* if the first step is `face 0 y`, the new active edge starts at the root and is to the left of `λ'_0`, so
  `β_n(1) ≠ λ'_0` (paper argument, not machine-checked here);
* if the first step is `east`, `β_n(1) = λ'_0` iff the first step of `ζ'` that consumes the whole upper-left list
  overshoots (creates stubs) rather than ending exactly at the root vertex (paper argument).
Hence no clause of `h1` may assume `β_n(1) ≠ λ'_0` at an east time.  What holds in general is the dichotomy
`betaE_old_or_new`: the root edge `e₀` of Stage A is the old active edge `λ_n` or a new edge.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

theorem rint_one_of_face_pos (ζ : ℕ → Step) {x y : ℕ} (hx : 1 ≤ x) (h0 : ζ 0 = Step.face x y) :
    RInt (stageN ζ 1) 0 := by
  have hs1 : stageN ζ 1 = KState.init.stepFace x y := by
    show (stageN ζ 0).step (ζ 0) = _
    rw [h0]; rfl
  rw [hs1]
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  have hf : ∃ B, (init.stepFace (x' + 1) y).faces = [(((List.range (x' + 1)).map (1 + ·)) ++ [0], B)] := by
    unfold KState.stepFace; simp [KState.init]
  obtain ⟨B, hB⟩ := hf
  refine ⟨_, by rw [hB]; exact List.mem_singleton_self _, (List.range x').map (1 + ·), [], 1 + x', ?_⟩
  simp [List.range_succ]

theorem leftOutHalf_root_of_face_pos (ζ : ℕ → Step) {x y : ℕ} (hx : 1 ≤ x) (h0 : ζ 0 = Step.face x y) :
    leftOutHalf ζ (endId ζ 0 false) = some (lamId ζ 0) := by
  have hs1 : stageN ζ 1 = KState.init.stepFace x y := by
    show (stageN ζ 0).step (ζ 0) = _
    rw [h0]; rfl
  have hp : ((stageN ζ 1).edge 0).missing = false := by
    rw [hs1]; unfold KState.stepFace KState.edge; simp [KState.init]
  have h := leftOutHalf_of_rint ζ (rint_one_of_face_pos ζ hx h0) hp
  have e1 : ((stageN ζ 1).edge 0).tail = endId ζ 0 false := by
    have h00 : (KState.init.edge 0).tail = 0 := rfl
    rw [hs1]; unfold KState.stepFace KState.edge endId; simp [KState.init, stageN, KState.active]
    exact h00.symm
  have e2 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
  rw [e1] at h
  rw [e2]; exact h

variable {ξ : ℤ → Step} {n : ℕ}

/-- **If the first step of `ζ'` is a face step with `x ≥ 1`, then `β_n(1) = λ'_0`** (`jbeta ξ n 0 = 0`). -/
theorem betaE_zero_of_face_pos (hc : CmpCtx ξ n) {x y : ℕ} (hx : 1 ≤ x)
    (h0 : shiftSeq ξ (n : ℤ) 0 = Step.face x y) :
    betaE ξ n 0 = lamId (shiftSeq ξ 0) n ∧ jbeta ξ n 0 = 0 := by
  have h1 : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := leftPathHalf_bedge hc.hL hc.hR 0
  rw [leftOutHalf_root_of_face_pos _ hx h0] at h1
  have h2 := Option.some.inj h1
  have h3 := (jbeta_spec hc 0).1
  rw [← h2] at h3
  have h4 : jbeta ξ n 0 = 0 := (KState.lamId_inj _ h3).symm
  exact ⟨by unfold betaE; rw [h4]; rfl, h4⟩

/-- **Old or new.**  At an east time the root edge of Stage A is the old active edge or a new edge. -/
theorem betaE_old_or_new (hUR : (stageN (shiftSeq ξ 0) n).UR = []) (k : ℕ) :
    betaE ξ n k = (stageN (shiftSeq ξ 0) n).active ∨ (stageN (shiftSeq ξ 0) n).E.length ≤ betaE ξ n k := by
  rcases Nat.eq_zero_or_pos (jbeta ξ n k) with h | h
  · left; unfold betaE; rw [h]; rfl
  · right; unfold betaE; exact lamId_new_east hUR _ h

/-- the old case is exactly `β_n(1) = λ'_0` -/
theorem betaE_old_iff (hc : CmpCtx ξ n) (k : ℕ) :
    betaE ξ n k = (stageN (shiftSeq ξ 0) n).active ↔ jbeta ξ n k = 0 := by
  constructor
  · intro h
    have h1 : lamId (shiftSeq ξ 0) (n + jbeta ξ n k) = lamId (shiftSeq ξ 0) (n + 0) := h
    have := KState.lamId_inj _ h1
    omega
  · intro h; unfold betaE; rw [h]; rfl

end BipolarBusemann.Internal.Section4

end
