module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A Slutsky lemma in pseudo-metric spaces that need not be separable

Mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub` needs a seminormed group that is second
countable.  The target of the step-path version of Donsker's theorem
(`UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}`) is pseudo-metrizable but not separable.  The same
proof works if the measurability of `ω ↦ dist (Y n ω) (X n ω)` is assumed instead
(`tendstoInDistribution_of_tendsto_dist`).
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {μ' : Measure Ω'} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Slutsky in a pseudo-metric space.**  If `X n → Z` in distribution and
`dist (Y n) (X n) → 0` in probability (with the distance measurable), then `Y n → Z` in
distribution. -/
theorem tendstoInDistribution_of_tendsto_dist [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated] {X Y : ι → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ') (hY : ∀ i, AEMeasurable (Y i) μ)
    (hD : ∀ i, AEMeasurable (fun ω ↦ dist (Y i ω) (X i ω)) μ)
    (hdist : ∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z (fun _ ↦ μ) μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) μ := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂(μ.map (Y n))) l (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    exact tendsto_iff_forall_lipschitz_integral_tendsto.2 this
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    simpa using! tendsto_const_nhds
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in l, |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
        + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂(μ.map (Y n))) (∫ ω, F ω ∂(μ.map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have hFY : AEMeasurable (fun x ↦ F (Y n x)) μ := hF_cont.measurable.comp_aemeasurable (hY n)
    have hFX : AEMeasurable (fun x ↦ F (X n x)) μ := hF_cont.measurable.comp_aemeasurable (hX n)
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) μ := by
      refine Integrable.of_bound hFY.aestronglyMeasurable (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) μ := by
      refine Integrable.of_bound hFX.aestronglyMeasurable (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) μ :=
      (h_int_Y.sub h_int_X).norm
    have hlt : NullMeasurableSet {x | dist (Y n x) (X n x) < ε / 2} μ :=
      nullMeasurableSet_lt (hD n) aemeasurable_const
    rw [integral_map (hY n) hF_cont.aestronglyMeasurable,
      integral_map (hX n) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂μ‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ a in {x | dist (Y n x) (X n x) < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂μ
        + ∫ a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, ‖F (Y n a) - F (X n a)‖ ∂μ := by
      symm
      simp_rw [← not_lt]
      exact integral_add_compl₀ hlt h_int_sub
    _ ≤ ∫ a in {x | dist (Y n x) (X n x) < ε / 2}, L * (ε / 2) ∂μ
        + ∫ a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, M ∂μ := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const hlt ?_
        intro x hx
        rw [← dist_eq_norm]
        exact (hF_lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_of_lt hx) L.2)
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert hF_bounded _ _
    _ = L * (ε / 2) * μ.real {x | dist (Y n x) (X n x) < ε / 2}
        + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
        + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
        + |∫ ω, F ω ∂(μ.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l
        (𝓝 (L * ε / 2 + M * 0 + 0)) by simpa using this
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hdist (ε / 2) (by positivity))
      exact this
    · have hXZ' := tendsto_iff_forall_lipschitz_integral_tendsto.1 hXZ.tendsto F ⟨M, hF_bounded⟩
        ⟨L, hF_lip⟩
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 hXZ'
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn

end BipolarBusemann.Infrastructure.Walk.Donsker
