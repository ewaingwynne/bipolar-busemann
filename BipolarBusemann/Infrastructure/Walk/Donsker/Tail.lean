module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Tail of the limit law and portmanteau bound
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- A second-moment tail estimate: `y² ν{|u| ≥ y} → 0`. -/
theorem tendsto_sq_mul_tail (ν : Measure ℝ) (hν : ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂ν ≠ ∞) :
    Tendsto (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2) * ν {u | y ≤ |u|}) atTop (𝓝 0) := by
  have hmeas : ∀ y : ℝ, MeasurableSet {u : ℝ | y ≤ |u|} :=
    fun y ↦ measurableSet_le measurable_const continuous_abs.measurable
  have hbound : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal (y ^ 2) * ν {u | y ≤ |u|} ≤
      ∫⁻ u, {u : ℝ | y ≤ |u|}.indicator (fun u ↦ ENNReal.ofReal (u ^ 2)) u ∂ν := by
    intro y hy
    rw [lintegral_indicator (hmeas y)]
    calc ENNReal.ofReal (y ^ 2) * ν {u | y ≤ |u|}
        = ∫⁻ u in {u | y ≤ |u|}, ENNReal.ofReal (y ^ 2) ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in {u | y ≤ |u|}, ENNReal.ofReal (u ^ 2) ∂ν := by
          refine setLIntegral_mono' (hmeas y) fun u hu ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have : y ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ hy hu 2
          simpa using this
  have hlim : Tendsto (fun y : ℝ ↦ ∫⁻ u, {u : ℝ | y ≤ |u|}.indicator
      (fun u ↦ ENNReal.ofReal (u ^ 2)) u ∂ν) atTop (𝓝 0) := by
    have hm2 : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ 2) := by fun_prop
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (l := atTop)
      (F := fun (y : ℝ) (u : ℝ) ↦ {u : ℝ | y ≤ |u|}.indicator
        (fun u ↦ ENNReal.ofReal (u ^ 2)) u)
      (f := fun _ ↦ (0 : ℝ≥0∞)) (bound := fun u ↦ ENNReal.ofReal (u ^ 2))
      (Eventually.of_forall fun y ↦ hm2.indicator (hmeas y))
      (Eventually.of_forall fun y ↦ Eventually.of_forall fun u ↦ Set.indicator_le_self _ _ u)
      hν (Eventually.of_forall fun u ↦ ?_)
    · simpa using this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |u|] with y hy
      simp [Set.indicator, not_le.2 hy]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ ↦ zero_le
  · filter_upwards [eventually_ge_atTop 0] with y hy using hbound y hy

theorem lintegral_sq_gaussianReal_ne_top (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂(gaussianReal μ v) ≠ ∞ := by
  have h := memLp_id_gaussianReal (μ := μ) (v := v) 2
  have h2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal μ v) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 (by simpa using h)
  have := h2.2
  simp only [HasFiniteIntegral] at this
  refine ne_of_lt (lt_of_eq_of_lt ?_ this)
  refine lintegral_congr fun u ↦ ?_
  rw [Real.enorm_eq_ofReal (sq_nonneg u)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : ℕ → Ω → ℝ}

/-- CLT tail bound along a growing block length. -/
theorem eventually_tail_le (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    {y : ℝ} {mm : ℕ → ℕ} (hmm : Tendsto mm atTop atTop) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, y * √(mm n : ℝ) ≤ x n) {γ : ℝ≥0∞} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, P {ω | x n < |∑ l ∈ Finset.range (mm n), ξ l ω|} ≤
      gaussianReal 0 (Var[ξ 0; P]).toNNReal {u | y ≤ |u|} + γ := by
  set ν := gaussianReal 0 (Var[ξ 0; P]).toNNReal with hν
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (P' := ν) (Y := id)
    (X := ξ) (HasLaw.id) h2 hindep hident
  rw [h0] at hclt
  set Z : ℕ → Ω → ℝ := fun k ω ↦ (√(k : ℝ))⁻¹ * (∑ l ∈ Finset.range k, ξ l ω - k * 0) with hZ
  have hF : IsClosed {u : ℝ | y ≤ |u|} := isClosed_le continuous_const continuous_abs
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (L := atTop) (hclt.tendsto.comp hmm) hF
  have hlt : atTop.limsup (fun n ↦ ((P.map (Z (mm n)) : Measure ℝ)) {u | y ≤ |u|}) < ν {u | y ≤ |u|} + γ := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right (measure_ne_top _ _) hγ.ne')
    simpa [Function.comp, ProbabilityMeasure.coe_mk] using hlim
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev, hx, hmm.eventually_gt_atTop 0] with n hn hxn hpos
  have hZm : AEMeasurable (Z (mm n)) P := hclt.forall_aemeasurable (mm n)
  have hmap := Measure.map_apply_of_aemeasurable hZm hF.measurableSet
  have hn' : P (Z (mm n) ⁻¹' {u | y ≤ |u|}) < ν {u | y ≤ |u|} + γ := by
    rw [← hmap]; exact hn
  refine le_trans (measure_mono fun ω hω ↦ ?_) hn'.le
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hZ] at hω ⊢
  have hsq : 0 < √(mm n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
  have e : |(√(mm n : ℝ))⁻¹ * (∑ l ∈ Finset.range (mm n), ξ l ω - (mm n : ℝ) * 0)| =
      |∑ l ∈ Finset.range (mm n), ξ l ω| / √(mm n : ℝ) := by
    rw [mul_zero, sub_zero, abs_mul, abs_inv, abs_of_pos hsq, div_eq_inv_mul]
  rw [e, le_div_iff₀ hsq]
  linarith

end BipolarBusemann.Infrastructure.Walk.Donsker
