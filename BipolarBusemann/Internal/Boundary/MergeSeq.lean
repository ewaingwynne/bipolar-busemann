module

public import Mathlib

/-!
# Lemma 2.15, right case: MG-b (packet IN7)

Two strictly increasing integer sequences whose ranges agree above some level have a common tail up
to a shift.
-/

@[expose] public section

namespace BipolarBusemann

theorem strictMono_unbounded (f : ℕ → ℤ) (hf : StrictMono f) (M : ℤ) : ∃ s, M < f s := by
  have h : ∀ k : ℕ, f 0 + k ≤ f k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hf (show k < k + 1 by omega)
      push_cast; omega
  refine ⟨(M - f 0 + 1).toNat, ?_⟩
  have := h (M - f 0 + 1).toNat
  omega

/-- MG-b. -/
theorem merge_of_tail (f g : ℕ → ℤ) (hf : StrictMono f) (hg : StrictMono g) (M : ℤ)
    (h : ∀ x : ℤ, M < x → (x ∈ Set.range f ↔ x ∈ Set.range g)) :
    ∃ s t : ℕ, ∀ n : ℕ, f (s + n) = g (t + n) := by
  classical
  have hs := strictMono_unbounded f hf M
  have ht := strictMono_unbounded g hg M
  set s := Nat.find hs with hsdef
  set t := Nat.find ht with htdef
  have hs1 : M < f s := Nat.find_spec hs
  have ht1 : M < g t := Nat.find_spec ht
  have hs2 : ∀ k, k < s → f k ≤ M := fun k hk => not_lt.mp (Nat.find_min hs hk)
  have ht2 : ∀ k, k < t → g k ≤ M := fun k hk => not_lt.mp (Nat.find_min ht hk)
  have hf' : StrictMono (fun n => f (s + n)) := fun a b hab => hf (by omega)
  have hg' : StrictMono (fun n => g (t + n)) := fun a b hab => hg (by omega)
  have hrange : Set.range (fun n => f (s + n)) = Set.range (fun n => g (t + n)) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      have hx : M < f (s + n) := lt_of_lt_of_le hs1 (hf.monotone (by omega))
      obtain ⟨k, hk⟩ := (h _ hx).mp ⟨s + n, rfl⟩
      have hkt : t ≤ k := by
        by_contra hlt
        have := ht2 k (by omega)
        omega
      exact ⟨k - t, by simp only []; rw [show t + (k - t) = k by omega, hk]⟩
    · rintro ⟨n, rfl⟩
      have hx : M < g (t + n) := lt_of_lt_of_le ht1 (hg.monotone (by omega))
      obtain ⟨k, hk⟩ := (h _ hx).mpr ⟨t + n, rfl⟩
      have hks : s ≤ k := by
        by_contra hlt
        have := hs2 k (by omega)
        omega
      exact ⟨k - s, by simp only []; rw [show s + (k - s) = k by omega, hk]⟩
  have := (StrictMono.range_inj_of_wellFoundedLT hf' hg').mp hrange
  exact ⟨s, t, fun n => congrFun this n⟩

end BipolarBusemann

end
