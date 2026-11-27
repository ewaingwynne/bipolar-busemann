module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleR2
public import BipolarBusemann.Frozen.Infinite.stage

/-!
# `rules_stage`: the rules R1, R2, R3 recover the walk from the flag-free stage map (packet LL-T1)

For the stage `stage ξ a k` (the first `k` steps `ξ (a+1), …, ξ (a+k)` applied to `λ_a`), the edge `λ_{a+j}` is
the active edge `lamId (shiftSeq ξ a) j` of the `j`-th stage.  `stageFF ξ a k j` is the flag-free rooted map of
the stage `stage ξ a k` rooted at the forward dart of `λ_{a+j}`.
-/

@[expose] public section

namespace BipolarBusemann

/-- The flag-free rooted rotation system of the stage `stage ξ a k`, rooted at the forward dart of
`λ_{a+j}`, `j ≤ k` (`stage ξ a k = stageN (shiftSeq ξ a) k` by definition).  Only `rot`, `edgeInv` and the orientation of the stage map are kept. -/
noncomputable def stageFF (ξ : ℤ → Step) (a : ℤ) (k j : ℕ) (hj : j ≤ k) :
    RFMapOn (Fin (2 * (stageN (shiftSeq ξ a) k).E.length)) :=
  KState.ffMap (stageN (shiftSeq ξ a) k) (KState.good_stageN (shiftSeq ξ a) k)
    (lamId (shiftSeq ξ a) j) (KState.rl_lamId_lt_stage (shiftSeq ξ a) hj)

/-- **Rules R1, R2, R3 as invariants of the stages.**  For `a < n < a + k`, in the flag-free map of
`stage ξ a k` rooted at `λ_n` (`n = a + j`): `Rule.step` is the step `ξ n`, `Rule.pred` is the root of `λ_{n-1}`
and `Rule.succ` is the root of `λ_{n+1}`. -/
theorem rules_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (j : ℕ) (hj0 : 0 < j) (hjk : j < k) :
    Rule.step (stageFF ξ a k j hjk.le) = some (ξ (a + j)) ∧
    Rule.pred (stageFF ξ a k j hjk.le) = some (stageFF ξ a k (j - 1) (by omega)).root ∧
    Rule.succ (stageFF ξ a k j hjk.le) = some (stageFF ξ a k (j + 1) (by omega)).root := by
  refine ⟨?_, ?_, ?_⟩
  · have := KState.rule_step_stageN (shiftSeq ξ a) hj0 hjk
    unfold stageFF
    rw [this]
    have h1 : shiftSeq ξ a (j - 1) = ξ (a + j) := by
      unfold shiftSeq
      congr 1
      omega
    rw [h1]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := KState.rule_pred_stageN (shiftSeq ξ a) (j := i) (k := k) (by omega)
    unfold stageFF
    simpa using this
  · exact KState.rule_succ_stageN (shiftSeq ξ a) hjk

end BipolarBusemann

end
