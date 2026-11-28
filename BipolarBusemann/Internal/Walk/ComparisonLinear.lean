module

public import BipolarBusemann.Internal.Walk.ComparisonTrunc

/-!
# The `h`-weighted expectation is the linear-weight expectation, up to a small error (packet IP3)

For `0 ≤ H ≤ C` measurable, `|U m - c m| ≤ ε m + K` and `n > 0`, `x ≥ 1`,
`|E[H densR] - (1/a) E[H · w⁺ · alive]| ≤ C/c ((2ε + K/x)(1 + N σ²/(2x²)) + K/x)`
with `a = x/(σ_L√n)` (`abs_integral_densR_sub_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem integrable_linWeight {n x : ℕ} (hn : 0 < n) (hx : 1 ≤ x) (N : ℕ) :
    Integrable (linWeight x N) W.lawN := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  set a : ℝ := (x : ℝ) / (W.sigmaL * √(n : ℝ)) with ha
  have ha0 : 0 < a := by positivity
  refine ((integrable_wgtW W n x N).abs.div_const a).mono' (measurable_linWeight x N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  rw [linWeight_eq W hn hx, Real.norm_eq_abs, abs_div, abs_of_pos ha0]
  refine div_le_div_of_nonneg_right ?_ ha0.le
  rw [abs_mul, abs_of_nonneg (aliveI_nonneg x N ζ), abs_of_nonneg (le_max_right _ _)]
  calc aliveI x N ζ * max (wgtW W n x N ζ) 0 ≤ 1 * |wgtW W n x N ζ| :=
        mul_le_mul (aliveI_le_one x N ζ) (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _)
          (by norm_num)
    _ = |wgtW W n x N ζ| := one_mul _

/-- **Linearisation of the `h`-weighted expectation.** -/
theorem abs_integral_densR_sub_le {n x : ℕ} (hn : 0 < n) (hx : 1 ≤ x) (N : ℕ)
    {H : (ℕ → Step) → ℝ} (hHm : Measurable H) {C : ℝ} (hH0 : ∀ ζ, 0 ≤ H ζ) (hHC : ∀ ζ, H ζ ≤ C)
    {ε K : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ m : ℕ, |renewalU (W.nu.map Lstep) m - renewalConst (W.nu.map Lstep) * m| ≤ ε * m + K) :
    |∫ ζ, H ζ * densR W.nu Lstep x N ζ ∂W.lawN -
        (1 / ((x : ℝ) / (W.sigmaL * √(n : ℝ)))) *
          ∫ ζ, H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) ∂W.lawN| ≤
      C * ((1 / renewalConst (W.nu.map Lstep)) *
        ((2 * ε + K / x) * (1 + N * W.sigmaL ^ 2 / (2 * (x : ℝ) ^ 2)) + K / x)) := by
  have hC : 0 ≤ C := (hH0 (fun _ ↦ Step.east)).trans (hHC _)
  obtain ⟨hI, hbound⟩ := l1_densR_sub_alive W hε hK hx N
  have hlin := integrable_linWeight W hn hx N
  have hHb : ∀ ζ, ‖H ζ‖ ≤ C := fun ζ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 ζ)]; exact hHC ζ
  have hdens : Integrable (densR W.nu Lstep x N) W.lawN := by
    have := hI.add hlin
    refine this.congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp
  have hi1 : Integrable (fun ζ ↦ H ζ * densR W.nu Lstep x N ζ) W.lawN :=
    hdens.bdd_mul hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hi2 : Integrable (fun ζ ↦ H ζ * linWeight x N ζ) W.lawN :=
    hlin.bdd_mul hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hi3 : Integrable (fun ζ ↦ H ζ * (densR W.nu Lstep x N ζ - linWeight x N ζ)) W.lawN :=
    hI.bdd_mul hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have ha0 : 0 < (x : ℝ) / (W.sigmaL * √(n : ℝ)) := by positivity
  have e1 : ∫ ζ, H ζ * linWeight x N ζ ∂W.lawN =
      (1 / ((x : ℝ) / (W.sigmaL * √(n : ℝ)))) *
        ∫ ζ, H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) ∂W.lawN := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only
    rw [linWeight_eq W hn hx]
    field_simp
  rw [← e1, ← integral_sub hi1 hi2]
  have e2 : ∀ ζ, H ζ * densR W.nu Lstep x N ζ - H ζ * linWeight x N ζ =
      H ζ * (densR W.nu Lstep x N ζ - linWeight x N ζ) := fun ζ ↦ by ring
  simp_rw [e2]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi4 : Integrable (fun ζ ↦ C * |densR W.nu Lstep x N ζ - linWeight x N ζ|) W.lawN :=
    hI.abs.const_mul C
  calc ∫ ζ, |H ζ * (densR W.nu Lstep x N ζ - linWeight x N ζ)| ∂W.lawN
      ≤ ∫ ζ, C * |densR W.nu Lstep x N ζ - linWeight x N ζ| ∂W.lawN := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ ↦ abs_nonneg _) hi4
          (Filter.Eventually.of_forall fun ζ ↦ ?_)
        show |H ζ * _| ≤ C * _
        rw [abs_mul, abs_of_nonneg (hH0 ζ)]
        exact mul_le_mul_of_nonneg_right (hHC ζ) (abs_nonneg _)
    _ = C * ∫ ζ, |densR W.nu Lstep x N ζ - linWeight x N ζ| ∂W.lawN := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hC

end BipolarBusemann.Internal.Walk
