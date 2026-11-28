module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/Schauder.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Schauder functions

Source-independent infrastructure for the Lévy–Ciesielski construction of Brownian motion on `[0,1]`.

* `tentFn x = max 0 (min x (1 - x))`: the tent of height `1/2` on `[0,1]`, zero outside.
* `unitClamp x = max 0 (min x 1)`: the clamp of `x` to `[0,1]`.
* `schauder n k t = (√(2^n))⁻¹ * tentFn (2^n t - k)`: the Schauder function `s_{n,k}`; it is supported on
  `[k 2^{-n}, (k+1) 2^{-n}]`, has peak `2^{-n/2-1}` at the midpoint, and is continuous.
* `schauder_nonneg`, `schauder_le`: `0 ≤ s_{n,k} ≤ 2^{-n/2-1}`.
* `schauder_mul_schauder_eq_zero`: disjoint supports at a fixed level.
* `abs_sum_schauder_le`: `|∑_{k<2^n} a_k s_{n,k}(t)| ≤ 2^{-n/2-1} max_k |a_k|`.
-/

open Finset

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- The tent function of height `1/2` supported on `[0,1]`. -/
def tentFn (x : ℝ) : ℝ := max 0 (min x (1 - x))

/-- The clamp of a real number to `[0,1]`. -/
def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)

/-- The Schauder function `s_{n,k}(t) = 2^{-n/2} * tent(2^n t - k)`. -/
noncomputable def schauder (n k : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * tentFn ((2 : ℝ) ^ n * t - k)

/-- The peak value `2^{-n/2-1}` of the level-`n` Schauder functions. -/
noncomputable def schauderBound (n : ℕ) : ℝ := (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2

lemma continuous_tentFn : Continuous tentFn := by
  unfold tentFn; fun_prop

lemma tentFn_nonneg (x : ℝ) : 0 ≤ tentFn x := le_max_left _ _

lemma tentFn_le (x : ℝ) : tentFn x ≤ 1 / 2 := by
  unfold tentFn
  refine max_le (by norm_num) ?_
  rcases le_total x (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma tentFn_eq_zero_of_not_mem {x : ℝ} (h : ¬ (0 < x ∧ x < 1)) : tentFn x = 0 := by
  unfold tentFn
  apply max_eq_left
  rw [min_le_iff]
  by_contra hc
  push Not at hc
  exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩

lemma lt_of_tentFn_ne_zero {x : ℝ} (h : tentFn x ≠ 0) : 0 < x ∧ x < 1 := by
  by_contra hc
  exact h (tentFn_eq_zero_of_not_mem hc)

lemma schauderBound_pos (n : ℕ) : 0 < schauderBound n := by
  unfold schauderBound
  have : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma continuous_schauder (n k : ℕ) : Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul (continuous_tentFn.comp (by fun_prop))

lemma schauder_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ schauder n k t := by
  unfold schauder
  have : 0 ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by positivity
  exact mul_nonneg this (tentFn_nonneg _)

lemma schauder_le (n k : ℕ) (t : ℝ) : schauder n k t ≤ schauderBound n := by
  unfold schauder schauderBound
  have h0 : 0 ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by positivity
  have := tentFn_le ((2 : ℝ) ^ n * t - k)
  nlinarith

/-- Support: if `s_{n,k}(t) ≠ 0` then `k < 2^n t < k + 1`. -/
lemma schauder_support {n k : ℕ} {t : ℝ} (h : schauder n k t ≠ 0) :
    (k : ℝ) < (2 : ℝ) ^ n * t ∧ (2 : ℝ) ^ n * t < k + 1 := by
  have h' : tentFn ((2 : ℝ) ^ n * t - k) ≠ 0 := by
    intro h0; apply h; unfold schauder; rw [h0, mul_zero]
  have := lt_of_tentFn_ne_zero h'
  constructor <;> linarith [this.1, this.2]

/-- Disjoint supports at a fixed level. -/
lemma schauder_mul_schauder_eq_zero {n k k' : ℕ} (hk : k ≠ k') (t : ℝ) :
    schauder n k t * schauder n k' t = 0 := by
  by_contra hc
  have h1 : schauder n k t ≠ 0 := left_ne_zero_of_mul hc
  have h2 : schauder n k' t ≠ 0 := right_ne_zero_of_mul hc
  have a := schauder_support h1
  have b := schauder_support h2
  have h3 : (k : ℝ) < k' + 1 := a.1.trans b.2
  have h4 : (k' : ℝ) < k + 1 := b.1.trans a.2
  have h3' : k < k' + 1 := by exact_mod_cast h3
  have h4' : k' < k + 1 := by exact_mod_cast h4
  omega

/-- The level-`n` combination `∑_{k<2^n} a_k s_{n,k}(t)` is bounded by `2^{-n/2-1} max |a_k|`. -/
lemma abs_sum_schauder_le (n : ℕ) (a : ℕ → ℝ) {B : ℝ} (hB : ∀ k < 2 ^ n, |a k| ≤ B) (t : ℝ) :
    |∑ k ∈ range (2 ^ n), a k * schauder n k t| ≤ B * schauderBound n := by
  have hB0 : 0 ≤ B := by
    have := hB 0 (by positivity)
    exact (abs_nonneg _).trans this
  have hb := schauderBound_pos n
  by_cases hex : ∃ k₀ ∈ range (2 ^ n), schauder n k₀ t ≠ 0
  · obtain ⟨k₀, hk₀, hne⟩ := hex
    rw [Finset.sum_eq_single_of_mem k₀ hk₀]
    · rw [abs_mul, abs_of_nonneg (schauder_nonneg n k₀ t)]
      exact mul_le_mul (hB k₀ (Finset.mem_range.1 hk₀)) (schauder_le n k₀ t)
        (schauder_nonneg _ _ _) hB0
    · intro k _ hk
      have := schauder_mul_schauder_eq_zero (n := n) hk t
      have h0 : schauder n k t = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hne
      rw [h0, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero (fun k hk => by rw [hex k hk, mul_zero]), abs_zero]
    positivity

end

end BipolarBusemann.Infrastructure.Brownian
