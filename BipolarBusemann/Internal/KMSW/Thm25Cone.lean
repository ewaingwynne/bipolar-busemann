module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR23
public import BipolarBusemann.Internal.KMSW.QCone
public import BipolarBusemann.Frozen.KMSW.IsConeWalk
public import BipolarBusemann.Frozen.KMSW.ConeWalk

/-!
# Cone walks and the boundary lists (packet K67, deliverables 4 and 6, walk side)

* `admRun_of_nonneg`, `admRun_of_cone`: every step of a cone walk is admissible (`x + 1 ≤ |UL|`, by Lemma 2.7(1)
  and `L ≥ 0`), i.e. `AdmRun w`;
* `LL_take_cone`: `LL = []` along every prefix of a cone walk;
* `isConeWalk_of_lengths`: the converse reading of Lemma 2.7(1): if `UR = LL = []`, `|UL| = ℓ`, `|LR| = r` and
  `|w| + 1 = n`, then `w` is a cone walk.
-/

@[expose] public section

namespace BipolarBusemann

namespace Thm25

theorem UL_length_of_nonneg (w : List Step) (h : ∀ j ≤ w.length, 0 ≤ Lw w j) :
    (((runSteps w).UL.length : ℕ) : ℤ) = Lw w w.length + 1 := by
  have hmin : walkMin (Lw w) w.length = 0 := KState.walkMin_eq_of_le h (Nat.zero_le _) (Lw_zero w)
  have := (lemma_2_7_lengths_list w).2.2.1
  rw [hmin] at this
  omega

theorem admRun_of_nonneg (w : List Step) (h : ∀ j ≤ w.length, 0 ≤ Lw w j) : AdmRun w := by
  induction w using List.reverseRecOn with
  | nil => exact AdmRun.nil
  | append_singleton w t ih =>
    have hw : ∀ j ≤ w.length, 0 ≤ Lw w j := fun j hj => by
      rw [← Lw_append_le w [t] hj]; exact h j (by simp; omega)
    refine AdmRun.snoc (ih hw) ?_
    cases t with
    | east => trivial
    | face x y =>
      show x + 1 ≤ (KState.kmapQ (runSteps w) _).UL.length
      have h1 := UL_length_of_nonneg w hw
      have h2 := h (w.length + 1) (by simp)
      have hLn : Lw (w ++ [Step.face x y]) (w.length + 1) = Lw w w.length - x := by
        simp [Lw, partSum_append_singleton, Step.vec]
        ring
      rw [hLn] at h2
      simp only [KState.kmapQ_UL, KState.fwdList, List.length_map]
      omega

theorem admRun_of_cone {n ℓ r : ℕ} (w : ConeWalk n ℓ r) : AdmRun w.1 :=
  admRun_of_nonneg w.1 (fun j hj => (w.2.2.2 j hj).1)

theorem partSum_take (w : List Step) {i j : ℕ} (h : i ≤ j) : partSum (w.take j) i = partSum w i := by
  simp [partSum, List.take_take, Nat.min_eq_left h]

/-- `LL = []` along every prefix of a cone walk (no new missing lower-left edge is ever created). -/
theorem LL_take_cone {n ℓ r : ℕ} (w : ConeWalk n ℓ r) (j : ℕ) (hj : j ≤ w.1.length) :
    (runSteps (w.1.take j)).LL = [] := by
  have hlen : (w.1.take j).length = j := by simp; omega
  have hL : ∀ i ≤ (w.1.take j).length, 0 ≤ Lw (w.1.take j) i := by
    intro i hi
    rw [hlen] at hi
    unfold Lw
    rw [partSum_take w.1 hi]
    exact (w.2.2.2 i (by omega)).1
  have hmin : walkMin (Lw (w.1.take j)) (w.1.take j).length = 0 :=
    KState.walkMin_eq_of_le hL (Nat.zero_le _) (Lw_zero _)
  have := (lemma_2_7_lengths_list (w.1.take j)).1
  rw [hmin] at this
  apply List.eq_nil_of_length_eq_zero
  omega

theorem isConeWalk_of_lengths {n ℓ r : ℕ} (w : List Step) (hn : w.length + 1 = n)
    (hLL : (runSteps w).LL.length = 0) (hUR : (runSteps w).UR.length = 0)
    (hUL : (runSteps w).UL.length = ℓ) (hLR : (runSteps w).LR.length = r) : IsConeWalk n ℓ r w := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma_2_7_lengths_list w
  rw [hLL] at h1
  rw [hLR] at h2
  rw [hUL] at h3
  rw [hUR] at h4
  have hmL : walkMin (Lw w) w.length = 0 := by push_cast at h1; omega
  have hmR : walkMin (Rw w) w.length = 1 - (r : ℤ) := by omega
  have hLend : Lw w w.length = (ℓ : ℤ) - 1 := by omega
  have hRend : Rw w w.length = 1 - (r : ℤ) := by push_cast at h4; omega
  refine ⟨hn, Prod.ext hLend hRend, fun j hj => ⟨?_, ?_⟩⟩
  · show 0 ≤ Lw w j
    have : walkMin (Lw w) w.length ≤ Lw w j :=
      Finset.inf'_le _ (by simpa [Nat.lt_succ_iff] using hj)
    omega
  · show 1 - (r : ℤ) ≤ Rw w j
    have : walkMin (Rw w) w.length ≤ Rw w j :=
      Finset.inf'_le _ (by simpa [Nat.lt_succ_iff] using hj)
    omega

end Thm25

end BipolarBusemann

end
