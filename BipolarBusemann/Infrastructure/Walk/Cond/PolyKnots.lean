module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Poly

/-!
# Knots of the polygonal walk (packet IP3)

The polygonal path `polyFun a n` interpolates linearly the points `((√n)⁻¹ ∑_{i<j} a i)` at the times
`j / n`.  We record its value at the knots (`polyFun_at_knot`) and that a lower bound at the knots
`j ≤ N` persists on the whole interval `[0, N / n]` (`polyFun_lower_of_knots`).
-/

@[expose] public section

noncomputable section

open BipolarBusemann.Infrastructure.Walk.Donsker

namespace BipolarBusemann.Infrastructure.Walk.Cond

/-- The value of the polygonal walk at the knot `N / n`. -/
theorem polyFun_at_knot (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (N : ℕ) :
    polyFun a n ((N : ℝ) / n) = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range N, a i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ) * ((N : ℝ) / n) = N := by field_simp
  rw [polyFun_eq_sum (N := N) (by rw [e])]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
  rw [e, unitClamp_of_one_le (by linarith), mul_one]

/-- A lower bound at the knots `j ≤ N` gives the same bound on the whole interval `[0, N / n]`. -/
theorem polyFun_lower_of_knots (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (N : ℕ) (c : ℝ)
    (h : ∀ j ≤ N, 0 ≤ c + (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range j, a i) {s : ℝ} (hs0 : 0 ≤ s)
    (hsN : s ≤ (N : ℝ) / n) : 0 ≤ c + polyFun a n s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hns : (n : ℝ) * s ≤ N := by
    have := mul_le_mul_of_nonneg_left hsN hn'.le
    rwa [mul_div_cancel₀ _ hn'.ne'] at this
  set j := ⌊(n : ℝ) * s⌋₊ with hj
  have hj0 : (j : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
  have hj1 : (n : ℝ) * s < j + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := Nat.floor_le_of_le hns
  rw [polyFun_eq_floor hs0]
  set lam := (n : ℝ) * s - j with hlam
  have hl0 : 0 ≤ lam := by linarith
  have hl1 : lam ≤ 1 := by linarith
  by_cases hjN' : j = N
  · have : lam = 0 := by
      have : (N : ℝ) ≤ (n : ℝ) * s := by rw [← hjN']; exact hj0
      have : lam ≤ 0 := by rw [hlam]; rw [hjN'] at *; linarith
      linarith
    rw [this, zero_mul, add_zero]
    exact h j hjN
  · have hj1N : j + 1 ≤ N := by omega
    have h0 := h j hjN
    have h1 := h (j + 1) hj1N
    rw [Finset.sum_range_succ] at h1
    have e : c + (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range j, a i + lam * a j) =
        (1 - lam) * (c + (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range j, a i) +
          lam * (c + (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range j, a i + a j)) := by ring
    rw [e]
    have := mul_nonneg (sub_nonneg.2 hl1) h0
    have := mul_nonneg hl0 h1
    linarith

end BipolarBusemann.Infrastructure.Walk.Cond
