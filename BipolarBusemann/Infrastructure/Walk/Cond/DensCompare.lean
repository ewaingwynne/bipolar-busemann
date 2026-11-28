module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Density
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma310
public import BipolarBusemann.Infrastructure.Walk.Cond.RenewalApprox

/-!
# The prefix density of `P̂ₓ` as a real weight, and its linearisation (packet IP3)

* `densR`: the real form of `dens`, `1{x + L_j ≥ 0, j ≤ n} · U(x + L_n) / U(x)`;
* `integral_Phat_eq_integral_mul_densR`: for a bounded measurable `H ≥ 0` of the first `n` coordinates,
  `∫ H dP̂ₓ = ∫ H · densR dμ` (formula (3.4));
* `abs_densR_sub_le`: pointwise, with `M = x + L_n`, `D̃ = 1{alive} · M / x`,
  `|densR - D̃| ≤ (1/c) (2 ε M⁺/x + K/x + K M⁺/x²)`, where `|U m - c m| ≤ ε m + K`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Cond

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ}

/-- The real prefix density `1{x + L_j ≥ 0, j ≤ n} · U(x + L_n) / U(x)`. -/
def densR (q : Measure α) (lstep : α → ℤ) (x n : ℕ) (ω : ℕ → α) : ℝ :=
  if ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j ω then
    renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n ω).toNat / renewalU (q.map lstep) x
  else 0

theorem dens_eq_ofReal_densR [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)] (x n : ℕ)
    (ω : ℕ → α) : dens q lstep x n ω = ENNReal.ofReal (densR q lstep x n ω) := by
  unfold dens densR
  split_ifs <;> simp

theorem densR_nonneg [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)] (x n : ℕ)
    (ω : ℕ → α) : 0 ≤ densR q lstep x n ω := by
  unfold densR
  split_ifs
  · have h1 := one_le_renewalU (p := q.map lstep) x
    have h2 := one_le_renewalU (p := q.map lstep) ((x : ℤ) + Lsum lstep n ω).toNat
    positivity
  · exact le_rfl

theorem measurable_densR (x n : ℕ) : Measurable (densR q lstep x n) := by
  unfold densR
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {ω : ℕ → α | ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j ω} =
        ⋂ j ∈ Finset.range (n + 1), {ω | 0 ≤ (x : ℤ) + Lsum lstep j ω} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_le measurable_const (measurable_const.add (CondWalk.measurable_Lsum lstep j))
  · exact (measurable_of_countable (fun z : ℤ => renewalU (q.map lstep) z.toNat /
      renewalU (q.map lstep) x)).comp (measurable_const.add (CondWalk.measurable_Lsum lstep n))

variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- **(3.4) in real form.**  For a nonnegative measurable `H` of the first `n` coordinates,
`∫ H dP̂ₓ = ∫ H · densR dμ`. -/
theorem integral_Phat_eq_integral_mul_densR (x n : ℕ) {H : (ℕ → α) → ℝ} (hH0 : ∀ ω, 0 ≤ H ω)
    (hHm : Measurable H) (hdep : DepFun n (fun ω => ENNReal.ofReal (H ω))) :
    ∫ ω, H ω ∂(Phat q lstep x) = ∫ ω, H ω * densR q lstep x n ω ∂(iidLaw q) := by
  have h1 : ∫ ω, H ω ∂(Phat q lstep x) = (∫⁻ ω, ENNReal.ofReal (H ω) ∂(Phat q lstep x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hH0) hHm.aestronglyMeasurable
  have h2 : ∫ ω, H ω * densR q lstep x n ω ∂(iidLaw q) =
      (∫⁻ ω, ENNReal.ofReal (H ω * densR q lstep x n ω) ∂(iidLaw q)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hH0 ω) (densR_nonneg x n ω))
      (hHm.mul (measurable_densR x n)).aestronglyMeasurable
  rw [h1, h2, lintegral_Phat_eq x n hdep]
  congr 2
  funext ω
  rw [ENNReal.ofReal_mul (hH0 ω), dens_eq_ofReal_densR]

/-- **Pointwise linearisation of the density.**  With `M = x + L_n`, `c = c_U`, and
`|U m - c m| ≤ ε m + K` for all `m`, for `x ≥ 1`:
`|densR - 1{alive} M/x| ≤ (1/c) (2 ε M⁺/x + K/x + K M⁺/x²)`. -/
theorem abs_densR_sub_le {ε K : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ m : ℕ, |renewalU (q.map lstep) m - renewalConst (q.map lstep) * m| ≤ ε * m + K)
    {x : ℕ} (hx : 1 ≤ x) (n : ℕ) (ω : ℕ → α) :
    |densR q lstep x n ω -
        (if ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j ω then ((x : ℝ) + (Lsum lstep n ω : ℤ)) / x else 0)| ≤
      (1 / renewalConst (q.map lstep)) *
        (2 * ε * (max ((x : ℝ) + (Lsum lstep n ω : ℤ)) 0) / x + K / x +
          K * (max ((x : ℝ) + (Lsum lstep n ω : ℤ)) 0) / x ^ 2) := by
  set c := renewalConst (q.map lstep) with hc
  have hc0 : 0 < c := renewalConst_pos
  have hK0 : 0 ≤ K := by
    have := hK 0
    simp [renewalU_zero] at this
    linarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases hal : ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j ω
  · simp only [densR]
    rw [if_pos hal, if_pos hal]
    set m := ((x : ℤ) + Lsum lstep n ω).toNat with hm
    have hn := hal n le_rfl
    have hmM : (m : ℝ) = (x : ℝ) + (Lsum lstep n ω : ℤ) := by
      have : (m : ℤ) = (x : ℤ) + Lsum lstep n ω := by omega
      exact_mod_cast this
    rw [← hmM]
    have hmax : max (m : ℝ) 0 = m := max_eq_left (Nat.cast_nonneg m)
    rw [hmax]
    set u := renewalU (q.map lstep) x with hu
    have hu1 := renewalConst_mul_add_one_le (p := q.map lstep) x
    have hu0 : c * x ≤ u := by
      have : (0 : ℝ) ≤ c := hc0.le
      nlinarith
    have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu0
    have h1 := hK m
    have h2 := hK x
    have hmn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have e : renewalU (q.map lstep) m / u - m / x =
        (renewalU (q.map lstep) m - c * m) / u + (m / x) * ((c * x - u) / u) := by
      field_simp
      ring
    rw [e]
    have hb1 : |(renewalU (q.map lstep) m - c * m) / u| ≤ (ε * m + K) / u := by
      rw [abs_div, abs_of_pos hupos]
      exact div_le_div_of_nonneg_right h1 hupos.le
    have hb2 : |(m / x) * ((c * x - u) / u)| ≤ (m / x) * ((ε * x + K) / u) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / x), abs_div, abs_of_pos hupos,
        abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hupos.le) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    have hfin : (ε * m + K) / u + (m / x) * ((ε * x + K) / u) =
        (2 * ε * m + K + K * m / x) / u := by field_simp; ring
    rw [hfin]
    have : (2 * ε * m + K + K * m / x) / u ≤ (2 * ε * m + K + K * m / x) / (c * x) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) hu0
    refine this.trans (le_of_eq ?_)
    field_simp
  · simp only [densR]
    rw [if_neg hal, if_neg hal]
    simp only [sub_zero, abs_zero]
    positivity

end BipolarBusemann.Infrastructure.Walk.Cond
