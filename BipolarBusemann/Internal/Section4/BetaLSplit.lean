module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLFinal
public import BipolarBusemann.Internal.Boundary.MergeUR

/-!
# Lemma 4.2 helpers (packet B2-pre): the list identity for `UL`

Mirror of `ur_split` (IN7): `UL (stageN ζ (N+m)) = P ++ X`, `UL (stageN ζ N) = P ++ Q`, with
`|X| ≤ m` and `|Q|` bounded by the total face width `Σ (x_k + 1)` of the steps.
-/

@[expose] public section

namespace BipolarBusemann

open KState

/-- The number of lower-left edges a step can remove from `UL`. -/
def stepW : Step → ℕ
  | Step.east => 0
  | Step.face x _ => x + 1

theorem stepEast_UL_exists (s : KState) : ∃ e, s.stepEast.UL = s.UL ++ [e] := by
  cases hU : s.UR with
  | nil => exact ⟨_, (stepEast_nil_fields s hU).2.1⟩
  | cons e UR' => exact ⟨_, (stepEast_cons_fields s e UR' hU).2.1⟩

theorem ul_split (ζ : ℕ → Step) (N : ℕ) :
    ∀ m : ℕ, ∃ P X Q : List ℕ, (stageN ζ (N + m)).UL = P ++ X ∧ (stageN ζ N).UL = P ++ Q ∧
      X.length ≤ m ∧ Q.length ≤ ∑ k ∈ Finset.range m, stepW (ζ (N + k)) := by
  intro m
  induction m with
  | zero => exact ⟨(stageN ζ N).UL, [], [], by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨P, X, Q, hUL, hUL0, hX, hQ⟩ := ih
    have hsucc : stageN ζ (N + (m + 1)) = (stageN ζ (N + m)).step (ζ (N + m)) := rfl
    rw [Finset.sum_range_succ]
    cases hz : ζ (N + m) with
    | east =>
      have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepEast := by
        rw [hz]; rfl
      have hw : stepW Step.east = 0 := rfl
      rw [hsucc, hstep, hw]
      obtain ⟨e, he⟩ := stepEast_UL_exists (stageN ζ (N + m))
      refine ⟨P, X ++ [e], Q, ?_, hUL0, ?_, ?_⟩
      · rw [he, hUL, List.append_assoc]
      · simp; omega
      · omega
    | face x y =>
      have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepFace x y := by
        rw [hz]; rfl
      have hw : stepW (Step.face x y) = x + 1 := rfl
      rw [hsucc, hstep, stepFace_UL, hUL, hw]
      have hfj : fj (stageN ζ (N + m)) x = P.length + X.length - 1 -
          min (P.length + X.length - 1) x := by
        simp only [fj, faceJ, hUL, List.length_append]
      rw [hfj]
      generalize hjdef : P.length + X.length - 1 - min (P.length + X.length - 1) x = j at *
      have hjb : P.length + X.length - j ≤ x + 1 := by omega
      rw [List.take_append]
      by_cases hj : j ≤ P.length
      · refine ⟨P.take j, [(stageN ζ (N + m)).E.length + fm (stageN ζ (N + m)) x], 
          P.drop j ++ Q, ?_, ?_, by simp, ?_⟩
        · rw [show j - P.length = 0 by omega]; simp
        · rw [hUL0, ← List.append_assoc, List.take_append_drop]
        · simp only [List.length_append, List.length_drop]
          omega
      · refine ⟨P, X.take (j - P.length) ++ [(stageN ζ (N + m)).E.length +
          fm (stageN ζ (N + m)) x], Q, ?_, hUL0, ?_, ?_⟩
        · rw [List.take_of_length_le (by omega), List.append_assoc]
        · simp only [List.length_append, List.length_take, List.length_singleton]; omega
        · omega

end BipolarBusemann

end
