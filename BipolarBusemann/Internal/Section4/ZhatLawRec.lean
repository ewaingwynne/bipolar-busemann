module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawShift

/-!
# The law of `Ẑ` (packet B4): the recursion of `Ẑ`

For a good sequence `ζ` (`L` and `R` unbounded below), with `a = NL_0 - 1` and `s = NR_1`,
`Ẑ ζ = ζ|[0,a) ++ [east] ++ Ẑ (shiftN s ζ)`: the first piece of `Ẑ` is the walk up to the first jump below `0`,
that jump is replaced by the east step at time `s - 1` (the step reaching the new minimum of `R`), and the
discarded excursion `[a + 1, s - 1)` does not enter.  This is `zl_zhat_lt`, `zl_zhat_eq`, `zl_zhat_add`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant

theorem zl_idxSet_shift {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (p : ℕ) :
    p ∈ IdxSet ζ ↔ p + 1 < NLk ζ 0 ∨ p + 1 = NRk ζ 1 ∨
      (NRk ζ 1 ≤ p ∧ p - NRk ζ 1 ∈ IdxSet (shiftN (NRk ζ 1) ζ)) := by
  set s := NRk ζ 1 with hs
  have hG'' := hG.shift s
  have hNR1 : NLk ζ 0 < s := NLk_lt_NRk hG.1 hG.2 0
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  have key : ∀ k, NRk ζ (k + 1) = s + NRk (shiftN s ζ) k ∧ NLk ζ (k + 1) = s + NLk (shiftN s ζ) k :=
    fun k => by
      have := ZlNRk_NLk_add_shift hG 1 k
      rwa [Nat.add_comm 1 k] at this
  simp only [IdxSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    rcases k with _ | k
    · left; simpa using hk2
    · right
      have e := key k
      rw [if_neg (by omega), e.1] at hk1
      rw [e.2] at hk2
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        by_cases hp : p + 1 = s
        · left; exact hp
        · right
          refine ⟨by simp only [NRk_zero] at hk1; omega, 0, by simp, by omega⟩
      · right
        have := le_NRk hG''.1 hG''.2 k
        refine ⟨by omega, k, ?_, by omega⟩
        rw [if_neg (by omega)]
        omega
  · rintro (h | h | ⟨h1, k, hk1, hk2⟩)
    · exact ⟨0, by simp, h⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [if_neg (by omega)]; omega
      · have e := key 0
        have := (NRk_lt_NLk hG''.1 0)
        rw [e.2]
        simp only [NRk_zero] at this
        omega
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [if_neg (by omega), (key k).1]
        by_cases hk0 : k = 0
        · subst hk0; simp only [NRk_zero]; omega
        · rw [if_neg hk0] at hk1
          omega
      · rw [(key k).2]
        omega

theorem zl_ph_lt {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) {n : ℕ} (hn : n < NLk ζ 0 - 1) : ph ζ n = n := by
  classical
  have hS : n ∈ IdxSet ζ := (zl_idxSet_shift hG n).2 (Or.inl (by omega))
  have hc : Nat.count (· ∈ IdxSet ζ) n = n := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_true_of_mem]
    · simp
    · intro y hy
      rw [Finset.mem_range] at hy
      exact (zl_idxSet_shift hG y).2 (Or.inl (by omega))
  have := Nat.nth_count (p := (· ∈ IdxSet ζ)) hS
  rw [hc] at this
  exact this

theorem zl_ph_eq {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) : ph ζ (NLk ζ 0 - 1) = NRk ζ 1 - 1 := by
  classical
  have hNR1 : NLk ζ 0 < NRk ζ 1 := NLk_lt_NRk hG.1 hG.2 0
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  have hS : NRk ζ 1 - 1 ∈ IdxSet ζ := (zl_idxSet_shift hG _).2 (Or.inr (Or.inl (by omega)))
  have hc : Nat.count (· ∈ IdxSet ζ) (NRk ζ 1 - 1) = NLk ζ 0 - 1 := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range (NRk ζ 1 - 1)).filter (· ∈ IdxSet ζ) = Finset.range (NLk ζ 0 - 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hy, hyS⟩
        rcases (zl_idxSet_shift hG y).1 hyS with h | h | ⟨h1, h2⟩ <;> omega
      · intro hy
        exact ⟨by omega, (zl_idxSet_shift hG y).2 (Or.inl (by omega))⟩
    rw [this]; simp
  have := Nat.nth_count (p := (· ∈ IdxSet ζ)) hS
  rw [hc] at this
  exact this

theorem zl_ph_add {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (m : ℕ) :
    ph ζ (NLk ζ 0 - 1 + 1 + m) = NRk ζ 1 + ph (shiftN (NRk ζ 1) ζ) m := by
  classical
  have hNR1 : NLk ζ 0 < NRk ζ 1 := NLk_lt_NRk hG.1 hG.2 0
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  have hG'' := hG.shift (NRk ζ 1)
  have hmem := ph_mem hG''.1 hG''.2 m
  have hS : NRk ζ 1 + ph (shiftN (NRk ζ 1) ζ) m ∈ IdxSet ζ :=
    (zl_idxSet_shift hG _).2 (Or.inr (Or.inr ⟨by omega, by simpa using hmem⟩))
  have hc1 : Nat.count (· ∈ IdxSet ζ) (NRk ζ 1) = NLk ζ 0 - 1 + 1 := by
    have e : NRk ζ 1 = (NRk ζ 1 - 1) + 1 := by omega
    rw [e, Nat.count_succ]
    have hb : Nat.count (· ∈ IdxSet ζ) (NRk ζ 1 - 1) = NLk ζ 0 - 1 := by
      rw [Nat.count_eq_card_filter_range]
      have : (Finset.range (NRk ζ 1 - 1)).filter (· ∈ IdxSet ζ) = Finset.range (NLk ζ 0 - 1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hy, hyS⟩
          rcases (zl_idxSet_shift hG y).1 hyS with h | h | ⟨h1, h2⟩ <;> omega
        · intro hy
          exact ⟨by omega, (zl_idxSet_shift hG y).2 (Or.inl (by omega))⟩
      rw [this]; simp
    have hbS : NRk ζ 1 - 1 ∈ IdxSet ζ := (zl_idxSet_shift hG _).2 (Or.inr (Or.inl (by omega)))
    rw [hb, if_pos hbS]
  have hc2 : Nat.count (fun k => (NRk ζ 1 + k) ∈ IdxSet ζ) (ph (shiftN (NRk ζ 1) ζ) m) = m := by
    have := Nat.count_nth_of_infinite (p := (· ∈ IdxSet (shiftN (NRk ζ 1) ζ)))
      (idxSet_infinite hG''.1 hG''.2) m
    refine Eq.trans ?_ this
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    rw [zl_idxSet_shift hG]
    constructor
    · rintro (h | h | ⟨h1, h2⟩)
      · omega
      · omega
      · simpa using h2
    · intro h
      exact Or.inr (Or.inr ⟨by omega, by simpa using h⟩)
  have hc : Nat.count (· ∈ IdxSet ζ) (NRk ζ 1 + ph (shiftN (NRk ζ 1) ζ) m) =
      NLk ζ 0 - 1 + 1 + m := by
    rw [Nat.count_add, hc1, hc2]
  have := Nat.nth_count (p := (· ∈ IdxSet ζ)) hS
  rw [hc] at this
  exact this

theorem zl_zhat_lt {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) {n : ℕ} (hn : n < NLk ζ 0 - 1) : Zhat ζ n = ζ n := by
  unfold Zhat; rw [zl_ph_lt hG hn]

theorem zl_zhat_eq {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) : Zhat ζ (NLk ζ 0 - 1) = Step.east := by
  unfold Zhat; rw [zl_ph_eq hG]; exact NRk_step_east hG.1 hG.2 0

theorem zl_zhat_add {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (m : ℕ) :
    Zhat ζ (NLk ζ 0 - 1 + 1 + m) = Zhat (shiftN (NRk ζ 1) ζ) m := by
  unfold Zhat; rw [zl_ph_add hG]; rfl

end BipolarBusemann.Internal.Section4

end
