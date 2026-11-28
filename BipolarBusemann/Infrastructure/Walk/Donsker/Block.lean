module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.CharacteristicFunction

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Characteristic function of a block of an i.i.d. sum

For an i.i.d. real sequence `X` with mean zero and variance `v`, the characteristic function of the
normalised block sum `n^{-1/2} ∑_{i ∈ [a, a + m)} X i` (its characteristic function is `φ(u/√n)^m`) converges, when `m / n → Δ`, to the
characteristic function of `N(0, Δ v)`.  This is the input of the finite-dimensional convergence
in `BipolarBusemann.Infrastructure.Walk.Donsker.Fdd`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology Real

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Second-order Taylor expansion of the characteristic function of a centred square integrable
real random variable, with the variance kept in the formula. -/
theorem taylor_charFun_two_var [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (h0 : P[X] = 0)
    (h2 : MemLp X 2 P) :
    (fun t : ℝ ↦ charFun (P.map X) t - (1 - (P[X ^ 2] : ℝ) * t ^ 2 / 2)) =o[𝓝 0]
      fun t ↦ t ^ 2 := by
  have hint : MemLp id 2 (P.map X) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hX]
    simpa using h2
  have key : ∀ t : ℝ, taylorWithinEval (charFun (P.map X)) 2 Set.univ 0 t =
      1 - (P[X ^ 2] : ℝ) * t ^ 2 / 2 := by
    intro t
    rw [taylorWithinEval_charFun_two_zero hX hint, h0]
    simp
  simp_rw [← key]
  convert! taylor_isLittleO_univ (contDiff_charFun hint) using 1
  · simp

/-- If `z n → 0` and `m n * z n → t` then `(1 + z n) ^ m n → exp t`. -/
theorem tendsto_one_add_pow_of_mul_tendsto {z : ℕ → ℂ} {m : ℕ → ℕ} {t : ℂ}
    (hz : Tendsto z atTop (𝓝 0)) (hmz : Tendsto (fun n ↦ (m n : ℂ) * z n) atTop (𝓝 t)) :
    Tendsto (fun n ↦ (1 + z n) ^ m n) atTop (𝓝 (exp t)) := by
  have hz1 : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 / 2 := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hz).eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [this] with n hn using hn.le
  -- `m n * log (1 + z n) → t`
  have hlog : Tendsto (fun n ↦ (m n : ℂ) * log (1 + z n)) atTop (𝓝 t) := by
    have hbd : Tendsto (fun n ↦ (m n : ℂ) * (log (1 + z n) - z n)) atTop (𝓝 0) := by
      have hb : ∀ᶠ n in atTop, ‖(m n : ℂ) * (log (1 + z n) - z n)‖ ≤
          ‖(m n : ℂ) * z n‖ * ‖z n‖ := by
        filter_upwards [hz1] with n hn
        have hn1 : ‖z n‖ < 1 := by linarith
        have h := Complex.norm_log_one_add_sub_self_le hn1
        rw [norm_mul]
        calc ‖(m n : ℂ)‖ * ‖log (1 + z n) - z n‖
            ≤ ‖(m n : ℂ)‖ * (‖z n‖ ^ 2 * (1 - ‖z n‖)⁻¹ / 2) := by gcongr
          _ ≤ ‖(m n : ℂ)‖ * (‖z n‖ ^ 2 * 2 / 2) := by
              gcongr
              have : (1 - ‖z n‖)⁻¹ ≤ 2 := by
                rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
              exact this
          _ = ‖(m n : ℂ) * z n‖ * ‖z n‖ := by rw [norm_mul]; ring
      have h0 : Tendsto (fun n ↦ ‖(m n : ℂ) * z n‖ * ‖z n‖) atTop (𝓝 0) := by
        have := (hmz.norm).mul (tendsto_zero_iff_norm_tendsto_zero.1 hz)
        simpa using this
      refine squeeze_zero_norm' hb ?_
      simpa using h0
    have := hmz.add hbd
    simp only [add_zero] at this
    refine this.congr fun n ↦ ?_
    ring
  have hne : ∀ᶠ n in atTop, 1 + z n ≠ 0 := by
    filter_upwards [hz1] with n hn h
    have : z n = -1 := by linear_combination h
    rw [this] at hn
    norm_num at hn
  have := (Complex.continuous_exp.tendsto t).comp hlog
  refine this.congr' ?_
  filter_upwards [hne] with n hn
  simp only [Function.comp]
  rw [Complex.exp_nat_mul, Complex.exp_log hn]

/-- **Block CLT in characteristic-function form.**  For a centred square-integrable `X0` with
variance `v` and `m n / n → Δ`, `φ(u / √n) ^ (m n) → exp (-Δ v u² / 2)`, the characteristic
function of `N(0, Δ v)`. -/
theorem tendsto_charFun_pow_block [IsProbabilityMeasure P] {X0 : Ω → ℝ}
    (mX0 : AEMeasurable X0 P) (h0 : P[X0] = 0) (h2 : MemLp X0 2 P)
    (m : ℕ → ℕ) {Δ : ℝ} (hΔ : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 Δ)) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ (charFun (P.map X0) ((√(n : ℝ))⁻¹ * u)) ^ m n) atTop
      (𝓝 (Complex.exp (-(Δ * P[X0 ^ 2] * u ^ 2 / 2 : ℝ)))) := by
  have hT := taylor_charFun_two_var mX0 h0 h2
  set v : ℝ := P[X0 ^ 2] with hv
  -- `s n = u / √n → 0`
  have hs : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * u) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.mul_const u
  have hT' := hT.comp_tendsto hs
  -- `z n = φ (s n) - 1`
  set z : ℕ → ℂ := fun n ↦ charFun (P.map X0) ((√(n : ℝ))⁻¹ * u) - 1 with hz
  have hnz : Tendsto (fun n : ℕ ↦ (n : ℂ) * z n) atTop (𝓝 (((-(v * u ^ 2 / 2) : ℝ)) : ℂ)) := by
    have hlo : (fun n : ℕ ↦ charFun (P.map X0) ((√(n : ℝ))⁻¹ * u) -
        (1 - v * ((√(n : ℝ))⁻¹ * u) ^ 2 / 2)) =o[atTop] fun n ↦ (1 / (n : ℝ)) := by
      have h1 : (fun n : ℕ ↦ ((√(n : ℝ))⁻¹ * u) ^ 2) =O[atTop] fun n ↦ (1 / (n : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound (u ^ 2) ?_
        filter_upwards with n
        rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs, mul_comm]
      refine (hT'.trans_isBigO h1).congr_left ?_
      intro n
      simp only [Function.comp]
      push_cast
      rfl
    have hmul := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℂ)) atTop).mul_isLittleO
      (Complex.isLittleO_ofReal_right.mpr hlo)
    have hmul1 : (fun n : ℕ ↦ (n : ℂ) * (charFun (P.map X0) ((√(n : ℝ))⁻¹ * u) -
        (1 - v * ((√(n : ℝ))⁻¹ * u) ^ 2 / 2))) =o[atTop] fun _ ↦ (1 : ℂ) := by
      refine hmul.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [this]
    have hmul2 := (Asymptotics.isLittleO_one_iff ℂ).1 hmul1
    have := hmul2.add (tendsto_const_nhds (x := (((-(v * u ^ 2 / 2) : ℝ)) : ℂ)))
    simp only [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hs2 : ((√(n : ℝ))⁻¹ : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hs2' : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (n : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, hs2]; simp
    simp only [hz]
    rw [mul_pow, hs2']
    push_cast
    field_simp
    ring
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have := ((continuous_charFun (μ := P.map X0)).tendsto 0).comp hs
    simpa [hz, charFun_zero] using this.sub_const 1
  have hmΔ : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n : ℝ)) atTop (𝓝 Δ) := hΔ
  have hmz : Tendsto (fun n ↦ (m n : ℂ) * z n) atTop
      (𝓝 (((Δ : ℝ) : ℂ) * (((-(v * u ^ 2 / 2) : ℝ)) : ℂ))) := by
    have := (Complex.continuous_ofReal.tendsto Δ |>.comp hmΔ).mul hnz
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [Function.comp]
    push_cast
    field_simp
  have := tendsto_one_add_pow_of_mul_tendsto hz0 hmz
  convert this using 2
  · simp [hz]
  · push_cast
    ring_nf

end BipolarBusemann.Infrastructure.Walk.Donsker
