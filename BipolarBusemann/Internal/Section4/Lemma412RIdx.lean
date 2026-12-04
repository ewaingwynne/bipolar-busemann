module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43EastMain
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Internal.Section4.Lemma412Main

/-!
# `HGReindex` (packet T6bF-2), part R1: the index shift of the east times

For `n = η_1` (the first time `R ≤ -1`, i.e. `τ_1`), the east times of `M_{0,∞}` after `τ_1` are the east times
of the shifted walk `shiftSeq ξ n`, shifted by `n`: `η_{m+1}(ζ₀) = n + η_m(ζ')`, `ζ' = shiftSeq ξ n`
(`eta_shift_succ`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

variable {ξ : ℤ → Step}

theorem shiftSeq_zero_add (ξ : ℤ → Step) (n i : ℕ) :
    shiftSeq ξ 0 (n + i) = shiftSeq ξ (n : ℤ) i := by
  have := shiftSeq_shift ξ (a := (n : ℤ)) (a' := 0) (by omega) i
  simpa using this

theorem Rw2_shift_add (ξ : ℤ → Step) (n t : ℕ) :
    Rw2 (shiftSeq ξ 0) (n + t) = Rw2 (shiftSeq ξ 0) n + Rw2 (shiftSeq ξ (n : ℤ)) t := by
  have h : shiftN n (shiftSeq ξ 0) = shiftSeq ξ (n : ℤ) := by
    funext i
    exact shiftSeq_zero_add ξ n i
  have := congrArg Prod.snd (ZwalkN_add_shiftN (shiftSeq ξ 0) n t)
  rw [h] at this
  simpa [Rw2] using this

theorem eta_eq_of_first {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k t : ℕ}
    (h1 : Rw2 ζ t ≤ -(k : ℤ)) (h2 : ∀ j < t, -(k : ℤ) < Rw2 ζ j) : eta ζ k = t := by
  obtain ⟨s1, s2⟩ := eta_spec hR k
  rcases lt_trichotomy (eta ζ k) t with h | h | h
  · exact absurd s1 (not_le.mpr (h2 _ h))
  · exact h
  · exact absurd h1 (not_le.mpr (s2 _ h))

/-- **The east times after `τ_1`.** -/
theorem eta_shift_succ (hR0 : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) {n : ℕ}
    (hn : n = eta (shiftSeq ξ 0) 1) (hR' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ (n : ℤ)) m ≤ c) (m : ℕ) :
    eta (shiftSeq ξ 0) (m + 1) = n + eta (shiftSeq ξ (n : ℤ)) m := by
  have hn1 : Rw2 (shiftSeq ξ 0) n = -1 := by
    have := eta_eq hR0 1; rw [← hn] at this; simpa using this
  have hn2 : ∀ j < n, (-1 : ℤ) < Rw2 (shiftSeq ξ 0) j := by
    have := (eta_spec hR0 1).2; rw [← hn] at this; simpa using this
  obtain ⟨s1, s2⟩ := eta_spec hR' m
  refine eta_eq_of_first hR0 ?_ ?_
  · rw [Rw2_shift_add, hn1]; push_cast; omega
  · intro j hj
    by_cases hjn : j < n
    · have := hn2 j hjn; push_cast; omega
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjn)
      have := s2 s (by omega)
      rw [Rw2_shift_add, hn1]; push_cast; omega

end BipolarBusemann.Internal.Section4

end
