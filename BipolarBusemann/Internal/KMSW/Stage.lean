module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.incr

/-!
# KMSW procedure: Lemma 2.7 (1) for the stage maps `stage ξ a k` of a two-sided walk
-/

@[expose] public section

namespace BipolarBusemann

theorem Zwalk_sub (ξ : ℤ → Step) {m n : ℤ} (h : m ≤ n) : Zwalk ξ n - Zwalk ξ m = incr ξ m n := by
  unfold Zwalk
  have key : ∀ {p q r : ℤ}, p ≤ q → q ≤ r → incr ξ p q + incr ξ q r = incr ξ p r := by
    intro p q r hpq hqr
    unfold incr
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hpq hqr, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  by_cases hm : 0 ≤ m
  · have hn : 0 ≤ n := hm.trans h
    simp only [hm, hn, if_true]
    rw [← key hm h]; abel
  · by_cases hn : 0 ≤ n
    · simp only [hm, hn, if_true, if_false]
      rw [← key (not_le.mp hm).le hn]; abel
    · simp only [hm, hn, if_false]
      have := key h (not_le.mp hn).le
      rw [← this]; abel

theorem partSum_range (ζ : ℕ → Step) (k j : ℕ) (hj : j ≤ k) :
    partSum ((List.range k).map ζ) j = ZwalkN ζ j := by
  unfold partSum ZwalkN
  rw [← List.map_take, List.take_range, Nat.min_eq_left hj]
  rw [List.map_map]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), Finset.sum_range_succ]
    simp

theorem ZwalkN_shiftSeq (ξ : ℤ → Step) (a : ℤ) (j : ℕ) :
    ZwalkN (shiftSeq ξ a) j = incr ξ a (a + j) := by
  induction j with
  | zero => simp [ZwalkN, incr]
  | succ j ih =>
    unfold ZwalkN at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold incr
    have hI : Finset.Ioc a (a + ((j + 1 : ℕ) : ℤ)) = insert (a + j + 1) (Finset.Ioc a (a + j)) := by
      ext x; simp; omega
    rw [hI, Finset.sum_insert (by simp)]
    simp [shiftSeq, add_assoc, add_comm]

/-- The running minimum in two-sided indexing: `min_{a ≤ j ≤ a + k} g j`. -/
theorem walkMin_eq_inf (g : ℤ → ℤ) (a : ℤ) (k : ℕ) :
    walkMin (fun j => g (a + j)) k =
      (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) g := by
  unfold walkMin
  apply le_antisymm
  · apply Finset.le_inf'
    intro i hi
    rw [Finset.mem_Icc] at hi
    have e : a + ((i - a).toNat : ℤ) = i := by omega
    calc _ ≤ g (a + (((i - a).toNat : ℕ) : ℤ)) :=
          Finset.inf'_le (fun j : ℕ => g (a + j)) (s := Finset.range (k + 1))
            (b := (i - a).toNat) (by simp; omega)
      _ = g i := by rw [e]
  · apply Finset.le_inf'
    intro j hj
    exact Finset.inf'_le g (by simp at hj ⊢; omega)

/-- Lemma 2.7 (1), the four boundary lengths of `m_{a,a+k}` in terms of the walk `Z = (L, R)` and
its running minima over `[a, a + k]`. -/
theorem lemma_2_7_lengths (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ((stage ξ a k).LL.length : ℤ) = (Zwalk ξ a).1 -
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).1) ∧
    ((stage ξ a k).LR.length : ℤ) = (Zwalk ξ a).2 -
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2) + 1 ∧
    ((stage ξ a k).UL.length : ℤ) = (Zwalk ξ (a + k)).1 -
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).1) + 1 ∧
    ((stage ξ a k).UR.length : ℤ) = (Zwalk ξ (a + k)).2 -
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2) := by
  have hst : stage ξ a k = runSteps ((List.range k).map (shiftSeq ξ a)) := stageN_eq_runSteps _ _
  have hlen : ((List.range k).map (shiftSeq ξ a)).length = k := by simp
  have key := lemma_2_7_lengths_list ((List.range k).map (shiftSeq ξ a))
  rw [hlen] at key
  have hLw : ∀ j ≤ k, Lw ((List.range k).map (shiftSeq ξ a)) j = (Zwalk ξ (a + j)).1 - (Zwalk ξ a).1 := by
    intro j hj
    unfold Lw
    rw [partSum_range _ _ _ hj, ZwalkN_shiftSeq, ← Zwalk_sub ξ (by omega : a ≤ a + j)]
    simp
  have hRw : ∀ j ≤ k, Rw ((List.range k).map (shiftSeq ξ a)) j = (Zwalk ξ (a + j)).2 - (Zwalk ξ a).2 := by
    intro j hj
    unfold Rw
    rw [partSum_range _ _ _ hj, ZwalkN_shiftSeq, ← Zwalk_sub ξ (by omega : a ≤ a + j)]
    simp
  have mL : walkMin (Lw ((List.range k).map (shiftSeq ξ a))) k =
      (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).1) -
        (Zwalk ξ a).1 := by
    rw [walkMin_congr hLw, walkMin_sub_const (fun j => (Zwalk ξ (a + j)).1), 
      walkMin_eq_inf (fun j => (Zwalk ξ j).1)]
  have mR : walkMin (Rw ((List.range k).map (shiftSeq ξ a))) k =
      (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2) -
        (Zwalk ξ a).2 := by
    rw [walkMin_congr hRw, walkMin_sub_const (fun j => (Zwalk ξ (a + j)).2),
      walkMin_eq_inf (fun j => (Zwalk ξ j).2)]
  rw [hst]
  obtain ⟨h1, h2, h3, h4⟩ := key
  rw [mL] at h1 h3
  rw [hLw k le_rfl] at h3
  rw [mR] at h2 h4
  rw [hRw k le_rfl] at h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end BipolarBusemann

end
