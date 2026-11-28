module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights

/-!
# `thm_1_7_iv`: the weights witness (packet B10b, S17.5 (2))

By (1.3) and (1.4) the weights have positive mass on a pair `(a, b)` with `a > b` and on a pair with `a < b`
(`Σ (a - 1) ω_{a,b} = Σ (b - 1) ω_{a,b} = 1`, finite, and some `ω_{a,b} ≠ 0` with `a ≠ b`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann
open scoped ENNReal NNReal

theorem t17_wts_aux (ω : ℕ+ → ℕ+ → ℝ≥0) (c d : ℕ+ × ℕ+ → ℕ)
    (hc : ∑' p : ℕ+ × ℕ+, ((c p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1)
    (hd : ∑' p : ℕ+ × ℕ+, ((d p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1)
    (hle : ∀ p, ω p.1 p.2 ≠ 0 → c p ≤ d p) (p0 : ℕ+ × ℕ+) (hlt : c p0 < d p0) (hω : ω p0.1 p0.2 ≠ 0) :
    False := by
  have h1 : ∀ p : ℕ+ × ℕ+, ((c p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) ≤ ((d p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) := by
    intro p
    by_cases h0 : ω p.1 p.2 = 0
    · simp [h0]
    · have := hle p h0
      gcongr
  have h2 : ((c p0 : ℕ) : ℝ≥0∞) * (ω p0.1 p0.2 : ℝ≥0∞) < ((d p0 : ℕ) : ℝ≥0∞) * (ω p0.1 p0.2 : ℝ≥0∞) := by
    have h2 : (ω p0.1 p0.2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hω
    exact (ENNReal.mul_lt_mul_iff_left h2 ENNReal.coe_ne_top).2 (by exact_mod_cast hlt)
  have := ENNReal.tsum_lt_tsum (i := p0) (f := fun p : ℕ+ × ℕ+ => ((c p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞))
    (g := fun p : ℕ+ × ℕ+ => ((d p : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞))
    (by rw [hc]; exact ENNReal.one_ne_top) h1 h2
  rw [hc, hd] at this
  exact lt_irrefl _ this

theorem t17_wts_gt (W : Weights) : ∃ a b : ℕ+, b < a ∧ W.ω a b ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨a0, b0, hne, hω⟩ := W.nonDiag
  have hab : a0 < b0 := lt_of_le_of_ne (le_of_not_gt fun h => hω (hno a0 b0 h)) hne
  refine t17_wts_aux W.ω (fun p => (p.1 : ℕ) - 1) (fun p => (p.2 : ℕ) - 1) W.sum_left W.sum_right
    (fun p hp => ?_) (a0, b0) ?_ hω
  · have : p.1 ≤ p.2 := le_of_not_gt fun h => hp (hno p.1 p.2 h)
    have := (PNat.coe_le_coe _ _).2 this
    omega
  · have := (PNat.coe_lt_coe _ _).2 hab
    have := a0.pos
    show (a0 : ℕ) - 1 < (b0 : ℕ) - 1
    omega

theorem t17_wts_lt (W : Weights) : ∃ a b : ℕ+, a < b ∧ W.ω a b ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨a0, b0, hne, hω⟩ := W.nonDiag
  have hab : b0 < a0 := lt_of_le_of_ne (le_of_not_gt fun h => hω (hno a0 b0 h)) (Ne.symm hne)
  refine t17_wts_aux W.ω (fun p => (p.2 : ℕ) - 1) (fun p => (p.1 : ℕ) - 1) W.sum_right W.sum_left
    (fun p hp => ?_) (a0, b0) ?_ hω
  · have : p.2 ≤ p.1 := le_of_not_gt fun h => hp (hno p.1 p.2 h)
    have := (PNat.coe_le_coe _ _).2 this
    omega
  · have := (PNat.coe_lt_coe _ _).2 hab
    have := b0.pos
    show (b0 : ℕ) - 1 < (a0 : ℕ) - 1
    omega

end BipolarBusemann.Internal.Section4

end
