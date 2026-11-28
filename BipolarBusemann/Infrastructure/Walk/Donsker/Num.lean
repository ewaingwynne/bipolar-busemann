module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Tail

/-!
# Choice of the scale `δ` in the oscillation bound

Real-variable tail estimates for a finite-second-moment law and the selection of `δ` making
`(T / δ + 2) · 4 · ν{|u| ≥ ε / (6 √(2δ))}` small.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- The real-valued tail function of a finite-second-moment probability law. -/
theorem tendsto_sq_mul_tail_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂ν ≠ ∞) :
    Tendsto (fun y : ℝ ↦ y ^ 2 * (ν {u | y ≤ |u|}).toReal) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_sq_mul_tail ν hν)
  refine h.congr fun y ↦ ?_
  simp [Function.comp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg y)]

theorem tendsto_tail_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂ν ≠ ∞) :
    Tendsto (fun y : ℝ ↦ (ν {u | y ≤ |u|}).toReal) atTop (𝓝 0) := by
  have h := tendsto_sq_mul_tail_real ν hν
  refine squeeze_zero' (Eventually.of_forall fun y ↦ ENNReal.toReal_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop 1] with y hy
  have hq : 0 ≤ (ν {u | y ≤ |u|}).toReal := ENNReal.toReal_nonneg
  exact le_mul_of_one_le_left hq (one_le_pow₀ hy)

/-- Choice of the scale `δ`. -/
theorem exists_delta (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂ν ≠ ∞) {T ε η δ0 : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ0 : 0 < δ0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ0 ∧
      (T / δ + 2) * 4 * (ν {u | ε / (6 * √(2 * δ)) ≤ |u|}).toReal ≤ η / 2 := by
  have hy : Tendsto (fun δ : ℝ ↦ ε / (6 * √(2 * δ))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun δ : ℝ ↦ 6 * √(2 * δ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun δ : ℝ ↦ 6 * √(2 * δ)) (𝓝 0) (𝓝 (6 * √(2 * 0))) := by
          refine Tendsto.const_mul _ ?_
          exact (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by simpa using hδ))
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h1
    have := this.const_mul_atTop hε
    simpa [div_eq_mul_inv] using this
  have hQ := (tendsto_tail_real ν hν).comp hy
  have hQ2 := (tendsto_sq_mul_tail_real ν hν).comp hy
  have hg : Tendsto (fun δ : ℝ ↦ (T / δ + 2) * 4 * (ν {u | ε / (6 * √(2 * δ)) ≤ |u|}).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have := ((hQ2.const_mul (4 * (72 * T / ε ^ 2))).add (hQ.const_mul 8))
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    simp only [Function.comp]
    have hs : (ε / (6 * √(2 * δ))) ^ 2 = ε ^ 2 / (72 * δ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hs]
    field_simp
    ring
  have h1 := hg.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ δ0 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδ0)
  obtain ⟨δ, ⟨ha, hb⟩, hc⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨δ, hc, hb, ha.le⟩

end BipolarBusemann.Infrastructure.Walk.Donsker
