module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.ConsumeUR

/-!
# Lemma 2.15, right case: the list identity for `UR` (packet IN7, MG-a)

`UR (stageN ζ (N+m)) = X ++ D` with `D` a suffix of `UR (stageN ζ N)` and `|X|` bounded by the total
face yield of the steps `ζ N, …, ζ (N+m-1)`.
-/

@[expose] public section

namespace BipolarBusemann

open KState

/-- The number of new `UR` edges created by a step. -/
def stepY : Step → ℕ
  | Step.east => 0
  | Step.face _ y => y

theorem ur_split (ζ : ℕ → Step) (N : ℕ) :
    ∀ m : ℕ, ∃ X D : List ℕ, (stageN ζ (N + m)).UR = X ++ D ∧ D <:+ (stageN ζ N).UR ∧
      X.length ≤ ∑ k ∈ Finset.range m, stepY (ζ (N + k)) := by
  intro m
  induction m with
  | zero => exact ⟨[], (stageN ζ N).UR, by simp, List.suffix_refl _, by simp⟩
  | succ m ih =>
    obtain ⟨X, D, hUR, hD, hX⟩ := ih
    have hsucc : stageN ζ (N + (m + 1)) = (stageN ζ (N + m)).step (ζ (N + m)) := rfl
    rw [Finset.sum_range_succ]
    cases hz : ζ (N + m) with
    | east =>
      have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepEast := by
        rw [hz]; rfl
      rw [hsucc, hstep]
      have hy : stepY Step.east = 0 := rfl
      cases hU : (stageN ζ (N + m)).UR with
      | nil =>
        rw [(stepEast_nil_fields _ hU).2.2.1]
        exact ⟨[], [], by simp, List.nil_suffix, by simp⟩
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hU).2.2.1]
        rw [hU] at hUR
        cases X with
        | nil =>
          have hD' : D = e0 :: UR' := by simpa using hUR.symm
          refine ⟨[], UR', by simp, ?_, by simp⟩
          rw [hD'] at hD
          exact (List.suffix_cons _ _).trans hD
        | cons x X' =>
          have : UR' = X' ++ D := (by simpa using hUR : e0 = x ∧ UR' = X' ++ D).2
          refine ⟨X', D, this, hD, ?_⟩
          simp at hX; omega
    | face x y =>
      have hstep : (stageN ζ (N + m)).step (ζ (N + m)) = (stageN ζ (N + m)).stepFace x y := by
        rw [hz]; rfl
      rw [hsucc, hstep]
      have hy : stepY (Step.face x y) = y := rfl
      refine ⟨(List.range y).map (fun i => (stageN ζ (N + m)).E.length +
        fm (stageN ζ (N + m)) x + 1 + i) ++ X, D, ?_, hD, ?_⟩
      · rw [stepFace_UR, hUR, List.append_assoc]
      · simp only [List.length_append, List.length_map, List.length_range]; omega

end BipolarBusemann

end
