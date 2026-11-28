module

public import BipolarBusemann.Infrastructure.Brownian.Schauder
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/GaussianMax.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Gaussian maxima and uniform convergence of the Lévy–Ciesielski partial sums

* `gaussian_abs_tail`: for `ξ ~ N(0,1)`, `P(a < |ξ|) ≤ 2 exp(-a²/2)` (Chernoff, `mgf_gaussianReal`).
* `ae_eventually_forall_abs_le`: if `ξ n k ~ N(0,1)` for all `n, k` (no independence is needed:
  only a union bound and the first Borel–Cantelli lemma), then almost surely, for all large `n`,
  `max_{k<2^n} |ξ n k| ≤ 2 √(n+1)`.
* `exists_continuous_tendstoUniformly_of_bound`: deterministic statement: if `|a n k| ≤ 2 √(n+1)` for
  all large `n` and `k < 2^n`, the partial sums `c t + ∑_{n<m} ∑_{k<2^n} a n k s_{n,k}(t)` converge
  uniformly on `ℝ` to a continuous limit.
* `ae_exists_continuous_tendstoUniformly`: the almost-sure version for Gaussian coefficients.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- The Lévy–Ciesielski partial sums `c t + ∑_{n<m} ∑_{k<2^n} a n k s_{n,k}(t)`. -/
noncomputable def lcPartialSum (c : ℝ) (a : ℕ → ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  c * t + ∑ n ∈ range m, ∑ k ∈ range (2 ^ n), a n k * schauder n k t

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Gaussian tail bound `P(a < |ξ|) ≤ 2 exp(-a²/2)` for a standard Gaussian `ξ`. -/
lemma gaussian_abs_tail {ξ : Ω → ℝ} (hξ : HasLaw ξ (gaussianReal 0 1) P) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a < |ξ ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
  have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * ξ ω)) P := fun t =>
    hξ.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  have h1 : P.real {ω | a ≤ ξ ω} ≤ Real.exp (-(a ^ 2 / 2)) := by
    have := measure_ge_le_exp_mul_mgf (μ := P) (X := ξ) a ha (hint a)
    rw [mgf_gaussianReal hξ, ← Real.exp_add] at this
    refine this.trans (le_of_eq ?_)
    congr 1; push_cast; ring
  have h2 : P.real {ω | ξ ω ≤ -a} ≤ Real.exp (-(a ^ 2 / 2)) := by
    have := measure_le_le_exp_mul_mgf (μ := P) (X := ξ) (-a) (neg_nonpos.2 ha) (hint (-a))
    rw [mgf_gaussianReal hξ, ← Real.exp_add] at this
    refine this.trans (le_of_eq ?_)
    congr 1; push_cast; ring
  calc P {ω | a < |ξ ω|} ≤ P ({ω | a ≤ ξ ω} ∪ {ω | ξ ω ≤ -a}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω
        rcases lt_abs.1 hω with h | h
        · exact Or.inl h.le
        · exact Or.inr (show ξ ω ≤ -a by linarith)
    _ ≤ P {ω | a ≤ ξ ω} + P {ω | ξ ω ≤ -a} := measure_union_le _ _
    _ = ENNReal.ofReal (P.real {ω | a ≤ ξ ω}) + ENNReal.ofReal (P.real {ω | ξ ω ≤ -a}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

lemma summable_levelBound :
    Summable (fun n : ℕ => ((2 : ℝ) ^ n * 2 * Real.exp (-(2 * ((n : ℝ) + 1))))) := by
  have hr : 2 * Real.exp (-2) < 1 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [this]
    have hp : 0 < Real.exp 2 := Real.exp_pos 2
    rw [mul_inv_lt_iff₀ hp]; linarith
  have hr0 : 0 ≤ 2 * Real.exp (-2) := by positivity
  have hs := (summable_geometric_of_lt_one hr0 hr).mul_left (2 * Real.exp (-2))
  refine hs.congr fun n => ?_
  have : Real.exp (-(2 * ((n : ℝ) + 1))) = Real.exp (-2) * Real.exp (-2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [this, mul_pow]; ring

/-- **Gaussian maxima.** If every `ξ n k` is standard Gaussian, then almost surely
`max_{k<2^n} |ξ n k| ≤ 2 √(n+1)` for all large `n`. -/
theorem ae_eventually_forall_abs_le (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n k, HasLaw (ξ n k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k < 2 ^ n, |ξ n k ω| ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
  set bad : ℕ → Set Ω := fun n => ⋃ k ∈ range (2 ^ n), {ω | 2 * Real.sqrt ((n : ℝ) + 1) < |ξ n k ω|}
    with hbad
  have hbound : ∀ n, P (bad n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * 2 * Real.exp (-(2 * ((n : ℝ) + 1)))) := by
    intro n
    have ht : ∀ k, P {ω | 2 * Real.sqrt ((n : ℝ) + 1) < |ξ n k ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-(2 * ((n : ℝ) + 1)))) := by
      intro k
      refine (gaussian_abs_tail (hξ n k) (by positivity)).trans (le_of_eq ?_)
      congr 3
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc P (bad n) ≤ ∑ k ∈ range (2 ^ n), P {ω | 2 * Real.sqrt ((n : ℝ) + 1) < |ξ n k ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ range (2 ^ n), ENNReal.ofReal (2 * Real.exp (-(2 * ((n : ℝ) + 1)))) :=
          sum_le_sum fun k _ => ht k
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * 2 * Real.exp (-(2 * ((n : ℝ) + 1)))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
          simp
  have hfin : (∑' n, P (bad n)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hbound) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_levelBound]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn k hk
  by_contra hc
  push Not at hc
  exact hn (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hc⟩)

lemma summable_levelSup :
    Summable (fun n : ℕ => 2 * Real.sqrt ((n : ℝ) + 1) * schauderBound n) := by
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt2
  have hr0 : 0 ≤ r := by positivity
  have hs1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hs2 := summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hs1.add hs2)
  · have := schauderBound_pos n; positivity
  · have hpow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    have hb : schauderBound n = r ^ n / 2 := by
      unfold schauderBound; rw [hpow, hr, inv_pow]
    have hsq : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    rw [hb]
    simp only [pow_one]
    have : 0 ≤ r ^ n := by positivity
    nlinarith

/-- **Deterministic uniform convergence.** If `|a n k| ≤ 2 √(n+1)` for all large `n` and `k < 2^n`, the
partial sums `c t + ∑_{n<m} ∑_{k<2^n} a n k s_{n,k}(t)` converge uniformly on `ℝ` to a continuous
function. -/
theorem exists_continuous_tendstoUniformly_of_bound (c : ℝ) (a : ℕ → ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ k < 2 ^ n, |a n k| ≤ 2 * Real.sqrt ((n : ℝ) + 1)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ TendstoUniformly (lcPartialSum c a) F atTop := by
  set f : ℕ → ℝ → ℝ := fun n t => ∑ k ∈ range (2 ^ n), a n k * schauder n k t with hf
  have hfu : ∀ᶠ n in cofinite, ∀ t : ℝ, ‖f n t‖ ≤ 2 * Real.sqrt ((n : ℝ) + 1) * schauderBound n := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn t
    rw [Real.norm_eq_abs]
    exact abs_sum_schauder_le n (a n) hn t
  have hU := tendstoUniformly_tsum_of_cofinite_eventually summable_levelSup hfu
  have hU' : TendstoUniformly (fun (N : ℕ) (t : ℝ) => ∑ n ∈ range N, f n t)
      (fun t => ∑' n, f n t) atTop :=
    fun v hv => tendsto_finset_range.eventually (hU v hv)
  have hU'' : TendstoUniformly (lcPartialSum c a) (fun t => c * t + ∑' n, f n t) atTop := by
    rw [Metric.tendstoUniformly_iff] at hU' ⊢
    intro ε hε
    filter_upwards [hU' ε hε] with m hm t
    have := hm t
    simp only [lcPartialSum, hf, Real.dist_eq] at this ⊢
    convert this using 2
    ring
  refine ⟨fun t => c * t + ∑' n, f n t, ?_, hU''⟩
  refine hU''.continuous (Filter.Eventually.frequently (Filter.Eventually.of_forall fun m => ?_))
  unfold lcPartialSum
  have := fun n k => continuous_schauder n k
  fun_prop

end

end BipolarBusemann.Infrastructure.Brownian
