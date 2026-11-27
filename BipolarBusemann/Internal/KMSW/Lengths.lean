module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Reach
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.Walk.Step_vec

/-!
# KMSW procedure: boundary lengths (Lemma 2.7 (1)), list level
-/

@[expose] public section

namespace BipolarBusemann

/-- The running minimum `min_{0 ≤ j ≤ n} f j`. -/
def walkMin (f : ℕ → ℤ) (n : ℕ) : ℤ := (Finset.range (n + 1)).inf' ⟨0, by simp⟩ f

theorem walkMin_succ (f : ℕ → ℤ) (n : ℕ) : walkMin f (n + 1) = min (f (n + 1)) (walkMin f n) := by
  unfold walkMin
  apply le_antisymm
  · apply le_min
    · exact Finset.inf'_le _ (by simp)
    · apply Finset.le_inf'
      intro j hj
      exact Finset.inf'_le _ (by simp at hj ⊢; omega)
  · apply Finset.le_inf'
    intro j hj
    by_cases h : j = n + 1
    · subst h; exact min_le_left _ _
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (by simp at hj ⊢; omega))

theorem walkMin_zero (f : ℕ → ℤ) : walkMin f 0 = f 0 := by
  simp [walkMin]

theorem walkMin_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ j ≤ n, f j = g j) : walkMin f n = walkMin g n := by
  unfold walkMin
  apply Finset.inf'_congr _ rfl
  intro j hj
  exact h j (by simpa [Nat.lt_succ_iff] using hj)

theorem walkMin_sub_const (f : ℕ → ℤ) (c : ℤ) (n : ℕ) :
    walkMin (fun j => f j - c) n = walkMin f n - c := by
  induction n with
  | zero => simp [walkMin_zero]
  | succ n ih => rw [walkMin_succ, walkMin_succ, ih]; omega

theorem partSum_append_le (w l : List Step) {j : ℕ} (h : j ≤ w.length) :
    partSum (w ++ l) j = partSum w j := by
  simp [partSum, List.take_append_of_le_length h]

theorem partSum_append_singleton (w : List Step) (t : Step) :
    partSum (w ++ [t]) (w.length + 1) = partSum w w.length + t.vec := by
  simp [partSum]

/-- The `L`-coordinate of the walk with increment list `w`. -/
def Lw (w : List Step) (j : ℕ) : ℤ := (partSum w j).1

/-- The `R`-coordinate of the walk with increment list `w`. -/
def Rw (w : List Step) (j : ℕ) : ℤ := (partSum w j).2

theorem Lw_append_le (w l : List Step) {j : ℕ} (h : j ≤ w.length) : Lw (w ++ l) j = Lw w j := by
  simp [Lw, partSum_append_le w l h]

theorem Rw_append_le (w l : List Step) {j : ℕ} (h : j ≤ w.length) : Rw (w ++ l) j = Rw w j := by
  simp [Rw, partSum_append_le w l h]

theorem Lw_zero (w : List Step) : Lw w 0 = 0 := by simp [Lw, partSum]
theorem Rw_zero (w : List Step) : Rw w 0 = 0 := by simp [Rw, partSum]

theorem runSteps_append_singleton (w : List Step) (t : Step) :
    runSteps (w ++ [t]) = (runSteps w).step t := by
  simp [runSteps, List.foldl_append]

/-- Lemma 2.7 (1), list level: the four boundary lengths in terms of the walk and its running minima. -/
theorem lemma_2_7_lengths_list (w : List Step) :
    ((runSteps w).LL.length : ℤ) = - walkMin (Lw w) w.length ∧
    ((runSteps w).LR.length : ℤ) = - walkMin (Rw w) w.length + 1 ∧
    ((runSteps w).UL.length : ℤ) = Lw w w.length - walkMin (Lw w) w.length + 1 ∧
    ((runSteps w).UR.length : ℤ) = Rw w w.length - walkMin (Rw w) w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [runSteps, KState.init, walkMin_zero, Lw_zero, Rw_zero]
  | append_singleton w t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hL : ∀ j ≤ w.length, Lw (w ++ [t]) j = Lw w j := fun j hj => Lw_append_le w _ hj
    have hR : ∀ j ≤ w.length, Rw (w ++ [t]) j = Rw w j := fun j hj => Rw_append_le w _ hj
    have hlen : (w ++ [t]).length = w.length + 1 := by simp
    have hLn : Lw (w ++ [t]) (w.length + 1) = Lw w w.length + t.vec.1 := by
      simp [Lw, partSum_append_singleton]
    have hRn : Rw (w ++ [t]) (w.length + 1) = Rw w w.length + t.vec.2 := by
      simp [Rw, partSum_append_singleton]
    rw [hlen, walkMin_succ, walkMin_succ, walkMin_congr hL, walkMin_congr hR, hLn, hRn,
      runSteps_append_singleton]
    have hI := KState.inv_runSteps w
    have hk : 0 < (runSteps w).UL.length := List.length_pos_iff.mpr hI.wf.ne
    generalize runSteps w = s at *
    generalize Lw w w.length = L at *
    generalize Rw w w.length = R at *
    generalize walkMin (Lw w) w.length = mL at *
    generalize walkMin (Rw w) w.length = mR at *
    cases t with
    | east =>
      simp only [Step.vec, KState.step]
      cases hUR : s.UR with
      | nil =>
        obtain ⟨-, hUL, hUR', hLR, hLL, -, -⟩ := KState.stepEast_nil_fields s hUR
        rw [hUR] at h4
        simp only [hUL, hUR', hLR, hLL, List.length_append, List.length_singleton, List.length_nil] at *
        push_cast at *
        omega
      | cons e UR' =>
        obtain ⟨-, hUL, hUR', hLR, hLL, -, -⟩ := KState.stepEast_cons_fields s e UR' hUR
        rw [hUR] at h4
        simp only [hUL, hUR', hLR, hLL, List.length_append, List.length_singleton, List.length_cons] at *
        push_cast at *
        omega
    | face x y =>
      simp only [Step.vec, KState.step]
      rw [KState.stepFace_UL, KState.stepFace_UR, KState.stepFace_LR, KState.stepFace_LL]
      simp only [KState.fj, KState.fm, KState.faceJ, KState.faceM, List.length_append,
        List.length_take, List.length_map, List.length_range, List.length_singleton]
      push_cast
      omega

end BipolarBusemann

end
