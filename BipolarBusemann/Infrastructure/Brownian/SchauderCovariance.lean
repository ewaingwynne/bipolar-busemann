module

public import BipolarBusemann.Infrastructure.Brownian.Schauder
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/SchauderCovariance.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# The covariance of the Lévy–Ciesielski partial sums

For `s, t ∈ [0,1]` we prove, without the completeness of the Haar system,
`s t + ∑_{n<m} ∑_{k<2^n} s_{n,k}(s) s_{n,k}(t) = covPartial m s t`
where `covPartial m s t = 2^{-m} ∑_{c<2^m} κ(2^m s - c) κ(2^m t - c)` (`κ = unitClamp`) is the
covariance of the level-`m` dyadic skeleton, and
`|covPartial m s t - min s t| ≤ 2^{-m}`.  Hence the partial-sum covariance converges to `min s t`,
uniformly in `s, t ∈ [0,1]` (`schauder_covariance_tendsto`, `abs_schauder_covariance_sub_min_le`).

This is the form `Σ_{n<m} Σ_k s_{n,k}(s) s_{n,k}(t) + s t → min s t` that is consumed to identify the
covariance of the limit process.  (`covPartial m` is the bilinear interpolation of `min` on the level-`m`
dyadic grid.)
-/

open Finset Filter Topology

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- Covariance of the level-`m` dyadic skeleton: `2^{-m} ∑_{c<2^m} κ(2^m s - c) κ(2^m t - c)`. -/
noncomputable def covPartial (m : ℕ) (s t : ℝ) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∑ c ∈ range (2 ^ m),
    unitClamp ((2 : ℝ) ^ m * s - c) * unitClamp ((2 : ℝ) ^ m * t - c)

lemma unitClamp_eq_half (x : ℝ) : unitClamp x = (unitClamp (2 * x) + unitClamp (2 * x - 1)) / 2 := by
  simp only [unitClamp, max_def, min_def]
  split_ifs <;> linarith

lemma tentFn_eq_half (x : ℝ) : tentFn x = (unitClamp (2 * x) - unitClamp (2 * x - 1)) / 2 := by
  simp only [unitClamp, tentFn, max_def, min_def]
  split_ifs <;> linarith

lemma unitClamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitClamp x = x := by
  simp only [unitClamp, max_def, min_def]
  split_ifs <;> linarith

lemma unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := le_max_left _ _

lemma unitClamp_le_one (x : ℝ) : unitClamp x ≤ 1 := by
  unfold unitClamp
  exact max_le (by norm_num) (min_le_right _ _)

lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ c ∈ range (2 * n), f c = ∑ k ∈ range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma covPartial_zero {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    covPartial 0 s t = s * t := by
  simp [covPartial, unitClamp_of_mem hs.1 hs.2, unitClamp_of_mem ht.1 ht.2]

lemma covPartial_succ (m : ℕ) (s t : ℝ) :
    covPartial (m + 1) s t =
      covPartial m s t + ∑ k ∈ range (2 ^ m), schauder m k s * schauder m k t := by
  have hsq : (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  unfold covPartial
  rw [show (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m by ring, show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 by ring,
    sum_range_two_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  set x := (2 : ℝ) ^ m * s - k with hx
  set y := (2 : ℝ) ^ m * t - k with hy
  have h1 : (2 : ℝ) ^ m * 2 * s - ((2 * k : ℕ) : ℝ) = 2 * x := by push_cast; rw [hx]; ring
  have h2 : (2 : ℝ) ^ m * 2 * s - ((2 * k + 1 : ℕ) : ℝ) = 2 * x - 1 := by push_cast; rw [hx]; ring
  have h3 : (2 : ℝ) ^ m * 2 * t - ((2 * k : ℕ) : ℝ) = 2 * y := by push_cast; rw [hy]; ring
  have h4 : (2 : ℝ) ^ m * 2 * t - ((2 * k + 1 : ℕ) : ℝ) = 2 * y - 1 := by push_cast; rw [hy]; ring
  have e1 : schauder m k s * schauder m k t =
      ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) * (tentFn x * tentFn y) := by
    unfold schauder; rw [← hx, ← hy]; ring
  rw [e1, hsq, h1, h2, h3, h4, unitClamp_eq_half x, unitClamp_eq_half y, tentFn_eq_half x,
    tentFn_eq_half y]
  ring

/-- The partial-sum covariance equals the skeleton covariance. -/
theorem schauder_covariance_eq (m : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s * t + ∑ n ∈ range m, ∑ k ∈ range (2 ^ n), schauder n k s * schauder n k t =
      covPartial m s t := by
  induction m with
  | zero => simp [covPartial_zero hs ht]
  | succ m ih => rw [sum_range_succ, covPartial_succ, ← ih]; ring

lemma sum_unitClamp (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ c ∈ range N, unitClamp (x - c) = min x N := by
  induction N with
  | zero => simp [hx]
  | succ N ih =>
    rw [sum_range_succ, ih]
    simp only [unitClamp, max_def, min_def]
    push_cast
    split_ifs <;> linarith

lemma covPartial_comm (m : ℕ) (s t : ℝ) : covPartial m s t = covPartial m t s := by
  unfold covPartial
  congr 1
  exact sum_congr rfl fun c _ => mul_comm _ _

lemma covPartial_bound_aux (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |covPartial m s t - s| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  set x := (2 : ℝ) ^ m * s with hxdef
  set y := (2 : ℝ) ^ m * t with hydef
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by rw [hxdef, hydef]; exact mul_le_mul_of_nonneg_left hst hp.le
  have hy1 : y ≤ 2 ^ m := by
    rw [hydef]; calc (2 : ℝ) ^ m * t ≤ 2 ^ m * 1 := mul_le_mul_of_nonneg_left ht hp.le
      _ = 2 ^ m := mul_one _
  have hs_eq : s = ((2 : ℝ) ^ m)⁻¹ * ∑ c ∈ range (2 ^ m), unitClamp (x - c) := by
    rw [sum_unitClamp _ hx0]
    push_cast
    rw [min_eq_left (hxy.trans hy1), hxdef]; field_simp
  set u := ((2 : ℝ) ^ m)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have hdiff : s - covPartial m s t =
      u * ∑ c ∈ range (2 ^ m), unitClamp (x - c) * (1 - unitClamp (y - c)) := by
    have hcov : covPartial m s t =
        u * ∑ c ∈ range (2 ^ m), unitClamp (x - c) * unitClamp (y - c) := rfl
    calc s - covPartial m s t
        = u * ∑ c ∈ range (2 ^ m), unitClamp (x - c) -
          u * ∑ c ∈ range (2 ^ m), unitClamp (x - c) * unitClamp (y - c) := by
          rw [← hs_eq, hcov]
      _ = _ := by
          rw [← mul_sub, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun c _ => ?_
          ring
  have hterm : ∀ c ∈ range (2 ^ m),
      0 ≤ unitClamp (x - c) * (1 - unitClamp (y - c)) ∧
      unitClamp (x - c) * (1 - unitClamp (y - c)) ≤ if c = ⌊y⌋₊ then 1 else 0 := by
    intro c _
    have a0 := unitClamp_nonneg (x - c)
    have a1 := unitClamp_le_one (x - c)
    have b0 := unitClamp_nonneg (y - c)
    have b1 := unitClamp_le_one (y - c)
    refine ⟨mul_nonneg a0 (by linarith), ?_⟩
    split_ifs with hc
    · nlinarith
    · by_cases hz : unitClamp (x - c) * (1 - unitClamp (y - c)) = 0
      · exact hz.le
      · exfalso
        have hA : unitClamp (x - c) ≠ 0 := left_ne_zero_of_mul hz
        have hB : 1 - unitClamp (y - c) ≠ 0 := right_ne_zero_of_mul hz
        have hA' : (c : ℝ) < x := by
          by_contra hh
          apply hA
          simp only [unitClamp, max_def, min_def]
          split_ifs <;> linarith
        have hB' : y < c + 1 := by
          by_contra hh
          apply hB
          simp only [unitClamp, max_def, min_def]
          split_ifs <;> linarith
        apply hc
        symm
        rw [Nat.floor_eq_iff (hx0.trans hxy)]
        exact ⟨by linarith, hB'⟩
  have hsum_nonneg : 0 ≤ ∑ c ∈ range (2 ^ m), unitClamp (x - c) * (1 - unitClamp (y - c)) :=
    sum_nonneg fun c hc => (hterm c hc).1
  have hsum_le : ∑ c ∈ range (2 ^ m), unitClamp (x - c) * (1 - unitClamp (y - c)) ≤ 1 := by
    calc _ ≤ ∑ c ∈ range (2 ^ m), (if c = ⌊y⌋₊ then (1 : ℝ) else 0) :=
          sum_le_sum fun c hc => (hterm c hc).2
      _ = if ⌊y⌋₊ ∈ range (2 ^ m) then 1 else 0 := by rw [sum_ite_eq']
      _ ≤ 1 := by split_ifs <;> norm_num
  rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff]; positivity)]
  rw [hdiff]
  calc _ ≤ u * 1 := mul_le_mul_of_nonneg_left hsum_le hu0
    _ = u := mul_one u

/-- The skeleton covariance is within `2^{-m}` of `min s t` on `[0,1]²`. -/
theorem abs_covPartial_sub_min_le (m : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |covPartial m s t - min s t| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  rcases le_total s t with h | h
  · rw [min_eq_left h]; exact covPartial_bound_aux m hs.1 h ht.2
  · rw [min_eq_right h, covPartial_comm]; exact covPartial_bound_aux m ht.1 h hs.2

/-- Uniform bound `|s t + ∑_{n<m} ∑_k s_{n,k}(s) s_{n,k}(t) - min s t| ≤ 2^{-m}` on `[0,1]²`. -/
theorem abs_schauder_covariance_sub_min_le (m : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |s * t + ∑ n ∈ range m, ∑ k ∈ range (2 ^ n), schauder n k s * schauder n k t - min s t| ≤
      ((2 : ℝ) ^ m)⁻¹ := by
  rw [schauder_covariance_eq m hs ht]; exact abs_covPartial_sub_min_le m hs ht

/-- The covariance of the partial sums `ξ_{-1} t + ∑_{n<m} ∑_k ξ_{n,k} s_{n,k}(t)` of i.i.d. standard
Gaussians converges to `min s t`: this is the identity `s t + ∑_{n<m} ∑_k s_{n,k}(s) s_{n,k}(t) → min s t`. -/
theorem schauder_covariance_tendsto {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ => s * t + ∑ n ∈ range m, ∑ k ∈ range (2 ^ n),
      schauder n k s * schauder n k t) atTop (𝓝 (min s t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  rw [Real.dist_eq]
  exact abs_schauder_covariance_sub_min_le m hs ht

end

end BipolarBusemann.Infrastructure.Brownian
