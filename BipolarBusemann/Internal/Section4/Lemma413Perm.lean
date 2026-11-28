module

public import Mathlib

/-!
# Lemma 4.13 (packet B3F): a rigidity lemma for permutations with the same cycles

`perm_eq_of_agree_off`: two permutations `τ`, `τ'` of a finite type that agree outside a set `O`, have the
same cycles (as sets), and such that every cycle contains at most two points of `O`, are equal.  (If they
differed, `τ'` would be `τ` composed with a transposition of two points of one cycle on that cycle, which
has the opposite sign; but two cycles with the same support have the same sign.)

`sameCycle_permCongr`: cycles of a permutation transported along an equivalence.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open Equiv

theorem ite_pos413 {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg413 {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

theorem perm_eq_of_agree_off {α : Type*} [Fintype α] [DecidableEq α] (τ τ' : Perm α) (O : Set α)
    (ha : ∀ a, a ∉ O → τ' a = τ a)
    (hb : ∀ a b, τ'.SameCycle a b ↔ τ.SameCycle a b)
    (hc : ∀ a b c, a ∈ O → b ∈ O → c ∈ O → τ.SameCycle a b → τ.SameCycle a c →
      a = b ∨ a = c ∨ b = c) : τ' = τ := by
  ext a
  by_contra hne
  have haO : a ∈ O := by
    by_contra h
    exact hne (ha a h)
  obtain ⟨a', h1⟩ : ∃ a', τ a' = τ' a := ⟨τ⁻¹ (τ' a), by simp⟩
  have hne' : a' ≠ a := fun h => hne (by rw [← h1, h])
  have hsc : τ.SameCycle a a' := by
    have h2 : τ.SameCycle a (τ' a) :=
      (hb _ _).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl τ' a))
    rw [← h1] at h2
    exact Perm.sameCycle_apply_right.mp h2
  have ha'O : a' ∈ O := by
    by_contra h
    have h3 := ha a' h
    rw [h1] at h3
    exact hne' (τ'.injective h3)
  obtain ⟨b, hb1⟩ : ∃ b, τ b = τ' a' := ⟨τ⁻¹ (τ' a'), by simp⟩
  have hba' : b ≠ a' := by
    intro h
    rw [h, h1] at hb1
    exact hne' (τ'.injective hb1.symm)
  have hscb : τ.SameCycle a b := by
    have h2 : τ.SameCycle a' (τ' a') :=
      (hb _ _).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl τ' a'))
    rw [← hb1] at h2
    exact hsc.trans (Perm.sameCycle_apply_right.mp h2)
  have hbO : b ∈ O := by
    by_contra h
    have h3 := ha b h
    rw [hb1] at h3
    exact hba' (τ'.injective h3)
  have hbeq : b = a := by
    rcases hc a a' b haO ha'O hbO hsc hscb with h | h | h
    · exact absurd h.symm hne'
    · exact h.symm
    · exact absurd h.symm hba'
  rw [hbeq] at hb1
  -- now `τ' a = τ a'` and `τ' a' = τ a`
  have hcyc : τ'.cycleOf a = τ.cycleOf a * swap a a' := by
    ext y
    rw [Perm.mul_apply, Perm.cycleOf_apply, Perm.cycleOf_apply]
    by_cases hy : τ.SameCycle a y
    · rw [ite_pos413 ((hb _ _).mpr hy)]
      by_cases hya : y = a
      · subst hya
        rw [swap_apply_left, ite_pos413 hsc, h1]
      · by_cases hya' : y = a'
        · subst hya'
          rw [swap_apply_right, ite_pos413 (Perm.SameCycle.refl τ a), hb1]
        · rw [swap_apply_of_ne_of_ne hya hya', ite_pos413 hy]
          by_cases hyO : y ∈ O
          · rcases hc a a' y haO ha'O hyO hsc hy with h | h | h
            · exact absurd h.symm hne'
            · exact absurd h.symm hya
            · exact absurd h.symm hya'
          · exact ha y hyO
    · rw [ite_neg413 (fun h => hy ((hb _ _).mp h))]
      have hya : y ≠ a := by
        rintro rfl
        exact hy (Perm.SameCycle.refl τ y)
      have hya' : y ≠ a' := by
        rintro rfl
        exact hy hsc
      rw [swap_apply_of_ne_of_ne hya hya', ite_neg413 hy]
  have hfix : ∀ σ : Perm α, σ.SameCycle a a' → σ a ≠ a := by
    intro σ hs hfx
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    rw [Perm.pow_apply_eq_self_of_apply_eq_self hfx] at hn
    exact hne' hn.symm
  have hτa : τ a ≠ a := hfix τ hsc
  have hτ'a : τ' a ≠ a := hfix τ' ((hb _ _).mpr hsc)
  have hsupp : (τ'.cycleOf a).support = (τ.cycleOf a).support := by
    ext y
    rw [Perm.mem_support_cycleOf_iff, Perm.mem_support_cycleOf_iff, hb, Perm.mem_support,
      Perm.mem_support]
    exact ⟨fun h => ⟨h.1, hτa⟩, fun h => ⟨h.1, hτ'a⟩⟩
  have hs1 := (Perm.isCycle_cycleOf τ' hτ'a).sign
  have hs2 := (Perm.isCycle_cycleOf τ hτa).sign
  have hs3 : Perm.sign (τ'.cycleOf a) = Perm.sign (τ.cycleOf a) * Perm.sign (swap a a') := by
    rw [hcyc, Perm.sign_mul]
  rw [Perm.sign_swap (fun h => hne' h.symm), hs1, hs2, hsupp] at hs3
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (τ.cycleOf a).support.card) with h | h <;>
    rw [h] at hs3 <;> revert hs3 <;> decide

theorem sameCycle_permCongr {α β : Type*} (G : α ≃ β) (f : Perm β) (a b : α) :
    (G.symm.permCongr f).SameCycle a b ↔ f.SameCycle (G a) (G b) := by
  have hpow : ∀ i : ℤ, ((G.symm.permCongr f) ^ i) a = G.symm ((f ^ i) (G a)) := by
    intro i
    have h1 : (G.symm.permCongr f) ^ i = G.symm.permCongr (f ^ i) :=
      (map_zpow (G.symm.permCongrHom) f i).symm
    rw [h1, Equiv.permCongr_apply]
    simp
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hpow] at hi
    rw [← hi]
    simp
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hpow, hi]
    simp

end BipolarBusemann.Internal.Section4

end
