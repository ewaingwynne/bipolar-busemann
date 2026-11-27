/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Increment
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Submart

/-!
# TB3 and TB5: the quadratic variation of `N` and the lower deviation of `R̂`

* `integral_incr_sq_ge` (TB3): `E⁰ ξ_j² ≥ v₀ (1 - U(x₁) P[T > j])`.
* `exists_qv_lower`: `∑_{j<n} E⁰ ξ_j² ≥ (v₀/2) n` for `n ≥ n₀`.
* `Phat_zero_Lsum_rstep_lower` (TB5): there are `c, p > 0` and `n₁` with
  `P̂₀[R_n ≤ -c √n] ≥ p` for `n ≥ n₁`, where `R_n = ∑_{i<n} rstep (ω i)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]
  (hR : RStepData q lstep rstep)
include hR

theorem integral_incr_sq_ge {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) {v0 : ℝ} {x1 : ℕ}
    (hv : ∀ l ≥ x1, v0 ≤ xiVar q lstep rstep l) (hv0 : 0 < v0) (j : ℕ) :
    v0 * (1 - renewalU (q.map lstep) x1 * persistProb (q.map lstep) j) ≤
      ∫ ω, incr q lstep rstep j ω ^ 2 ∂(Phat q lstep 0) := by
  set P := Phat q lstep 0
  set S : Set (ℕ → α) := {ω | x1 ≤ level lstep 0 j ω} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_level 0 j)
  have hint : Integrable (fun ω => incr q lstep rstep j ω ^ 2) P := by
    refine (integrable_eval (integrable_bound_sq hR hη hmom) 0 j).mono'
      ((measurable_incr (q := q) (lstep := lstep) (rstep := rstep) j).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc incr q lstep rstep j ω ^ 2 = |incr q lstep rstep j ω| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (abs_incr_le hR j ω) 2
  have h1 : ∫ ω, incr q lstep rstep j ω ^ 2 ∂P =
      ∫ ω, xiVar q lstep rstep (level lstep 0 j ω) ∂P := by
    rw [← integral_condExp ((coordFiltration α).le j) (μ := P) (f := fun ω => incr q lstep rstep j ω ^ 2)]
    exact integral_congr_ae (condExp_incr_sq hR hη hmom j)
  have hxint : Integrable (fun ω => xiVar q lstep rstep (level lstep 0 j ω)) P := by
    refine Integrable.of_bound (C := 3 * ∫ s, bound q lstep rstep s ^ 2 ∂q) ?_
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) 0 j
        (xiVar q lstep rstep)).mono ((coordFiltration α).le j)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (xiVar_nonneg _)]
      exact xiVar_le hR hη hmom _
  have h2 : ∫ ω, S.indicator (fun _ => v0) ω ∂P ≤ ∫ ω, xiVar q lstep rstep (level lstep 0 j ω) ∂P := by
    refine integral_mono ((integrable_const v0).indicator hSm) hxint fun ω => ?_
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]; exact hv _ h
    · rw [Set.indicator_of_notMem h]; exact xiVar_nonneg _
  rw [integral_indicator_const _ hSm] at h2
  rw [h1]
  refine le_trans ?_ h2
  simp only [smul_eq_mul]
  have hSc : P.real Sᶜ ≤ renewalU (q.map lstep) x1 * persistProb (q.map lstep) j := by
    have h3 := Phat_zero_level_lt_le (q := q) (lstep := lstep) j x1
    have hsub : Sᶜ ⊆ {ω : ℕ → α | Lsum lstep j ω < x1} := by
      intro ω hω
      simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, level] at hω ⊢
      omega
    have h4 := (measure_mono (μ := P) hsub).trans h3
    have h5 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one (one_le_renewalU _)),
      iidLaw_nonneg_real] at h5
    exact h5
  have : P.real S = 1 - P.real Sᶜ := by rw [probReal_compl_eq_one_sub hSm]; ring
  rw [this]
  nlinarith

theorem exists_qv_lower {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    ∃ v : ℝ, 0 < v ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
      v * n ≤ ∑ j ∈ Finset.range n, ∫ ω, incr q lstep rstep j ω ^ 2 ∂(Phat q lstep 0) := by
  obtain ⟨v0, hv0, x1, hv⟩ := exists_xiVar_lower hR (integrable_rstep_sq_of_moment hR hη hmom)
  set Ux := renewalU (q.map lstep) x1
  set C0 := persistConst (q.map lstep)
  have hUx : 0 ≤ Ux := le_trans zero_le_one (one_le_renewalU _)
  have hC0 : 0 < C0 := persistConst_pos
  refine ⟨v0 / 2, by positivity, ⌈(4 * Ux * C0) ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hsq : 4 * Ux * C0 ≤ √(n : ℝ) := by
    rw [show 4 * Ux * C0 = √((4 * Ux * C0) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : ((⌈(4 * Ux * C0) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(4 * Ux * C0) ^ 2⌉₊ ≤ n)
    exact (Nat.le_ceil _).trans this
  have hsum : ∑ j ∈ Finset.range n, v0 * (1 - Ux * persistProb (q.map lstep) j) ≤
      ∑ j ∈ Finset.range n, ∫ ω, incr q lstep rstep j ω ^ 2 ∂(Phat q lstep 0) :=
    Finset.sum_le_sum fun j _ => integral_incr_sq_ge hR hη hmom hv hv0 j
  refine le_trans ?_ hsum
  have e : ∑ j ∈ Finset.range n, v0 * (1 - Ux * persistProb (q.map lstep) j) =
      v0 * (n - Ux * ∑ j ∈ Finset.range n, persistProb (q.map lstep) j) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp [Finset.mul_sum]
  rw [e]
  have hps := sum_persistProb_le (p := q.map lstep) n
  have hsn := Real.sq_sqrt hnpos.le
  have : Ux * ∑ j ∈ Finset.range n, persistProb (q.map lstep) j ≤ Ux * (2 * C0 * √n) :=
    mul_le_mul_of_nonneg_left hps hUx
  have h5 : Ux * (2 * C0 * √n) ≤ n / 2 := by
    have : 2 * (Ux * C0) * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) / 2 := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    nlinarith [Real.mul_self_sqrt hnpos.le]
  nlinarith

/-- **TB5 (lower deviation of `R̂`).** There are `c, p > 0` and `n₁` with
`P̂₀[R_n ≤ -c √n] ≥ p` for all `n ≥ n₁`, where `R_n = ∑_{i<n} rstep (ω i)`. -/
theorem Phat_zero_Rsum_lower {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : ℝ, 0 < p ∧ ∃ n1 : ℕ, ∀ n ≥ n1,
      p ≤ (Phat q lstep 0 {ω | (Lsum rstep n ω : ℝ) ≤ -c * √n}).toReal := by
  obtain ⟨v, hv, n0, hn0⟩ := exists_qv_lower hR hη hmom
  have hVnn : 0 ≤ ∫ s, bound q lstep rstep s ^ 2 ∂q := integral_nonneg fun s => sq_nonneg _
  obtain ⟨c, hc, p, hp, n1, h⟩ := Probability.martingale_lower_deviation_of_integral_moment
    (μ := Phat q lstep 0) (coordFiltration α) (ξ := incr q lstep rstep) (η := η)
    (V := 3 * ∫ s, bound q lstep rstep s ^ 2 ∂q + 1)
    (C := 3 * ∫ s, bound q lstep rstep s ^ (2 + η) ∂q) (v := v)
    (fun j => stronglyMeasurable_incr j) hη (fun j => integrable_incr_rpow hR hη hmom j)
    (fun j => condExp_incr hR j)
    (fun j => by
      filter_upwards [condExp_incr_sq hR hη hmom j] with ω hω
      rw [hω]; linarith [xiVar_le hR hη hmom (level lstep 0 j ω)])
    (fun j => integral_incr_rpow_le hR hη hmom j) (by linarith) hv ⟨n0, hn0⟩
  refine ⟨c, hc, p, hp, n1, fun n hn => (h n hn).trans ?_⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ hω
  have e : (Lsum rstep n ω : ℝ) = ∑ j ∈ Finset.range n, (rstep (ω j) : ℝ) := by simp [Lsum]
  rw [e]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold incr
  linarith [Dstep_nonneg hR (level lstep 0 j ω)]

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
