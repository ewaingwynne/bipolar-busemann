module

public import BipolarBusemann.Internal.Walk.ComparisonLinear
public import BipolarBusemann.Internal.Walk.ComparisonWeak

/-!
# Step V3: the conditioned walk started at `x_n ≈ y σ_L √n` converges in fdd (packet IP3)

Main result `tendsto_condWalk_fdd`: for a sequence (or any filter) with `n_i → ∞` and
`x_i / (σ_L √n_i) → y > 0`, bounded continuous `G` on `(ℝ × ℝ)^{k+1}` and times `0 < t₀ < ⋯ < t_k`,

`E^_{x_i}[G(condWalk W n_i x_i · (tⱼ))] → E[G((A^y_{tⱼ}, ρ (A^y_{tⱼ} - y) + √(1-ρ²) B_{tⱼ})ⱼ)]`

where `A^y = ‖y e₁ + (B⁰,B¹,B²)‖` is BES(3) from `y` and `B = B³` is an independent Brownian motion
(the second coordinate of the walk starts at `0`, whence the shift `ρ y`).  The proof combines the
`h`-transform identity (3.4) (`integral_Phat_condWalk`), the `L¹` linearisation of `U(·)/U(x)`
(F5(e), `abs_integral_densR_sub_le`), uniform integrability from the second moment
(`integral_trunc_sub_le`), the free Donsker theorem with the killed-functional continuity
(`tendsto_integral_alive_trunc`) and the Doob transform identity (`integral_doob_planar`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Infrastructure.Brownian (w4Measure besProcess isBrownianReal_w4B)

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The truncated limit functionals converge to the untruncated one as `K → ∞`. -/
theorem tendsto_trunc_limit {k : ℕ} {y : ℝ} (t : Fin (k + 1) → ℝ≥0)
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    (hG0 : ∀ z, 0 ≤ G z) :
    Tendsto (fun m : ℕ ↦ ∫ ω, Fn G indPos (m : ℝ) (limPar y t, planarPath W.rho ω) ∂w4Measure)
      atTop (𝓝 (∫ ω, Fw G indPos (limPar y t, planarPath W.rho ω) ∂w4Measure)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hGb 0)
  have hint : Integrable (fun ω ↦ C * |y + BipolarBusemann.Infrastructure.Brownian.w4B 0
      (t (Fin.last k)) ω|) w4Measure := by
    have h1 := (isBrownianReal_w4B 0).toIsPreBrownianReal.integrable_eval (t (Fin.last k))
    exact (((integrable_const y).add h1).abs).const_mul C
  refine tendsto_integral_of_dominated_convergence _ (fun m ↦ ?_) hint
    (fun m ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact (measurable_Fn_comp hG measurable_indPos _ _ (measurable_planarPath _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    unfold Fn
    simp only [wgt_planarPath]
    have h4 : 0 ≤ min (max (y + BipolarBusemann.Infrastructure.Brownian.w4B 0 (t (Fin.last k)) ω) 0)
        (m : ℝ) := le_min (le_max_right _ _) (Nat.cast_nonneg m)
    have hi0 : 0 ≤ indPos (minVal (limPar y t) (planarPath W.rho ω)) := by
      unfold indPos; split_ifs <;> norm_num
    have hi1 : indPos (minVal (limPar y t) (planarPath W.rho ω)) ≤ 1 := by
      unfold indPos; split_ifs <;> norm_num
    rw [abs_mul, abs_of_nonneg (mul_nonneg h4 hi0)]
    refine mul_le_mul (hGb _) ?_ (mul_nonneg h4 hi0) hC
    calc _ ≤ min (max (y + BipolarBusemann.Infrastructure.Brownian.w4B 0 (t (Fin.last k)) ω) 0)
          (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hi1 h4
      _ ≤ |y + BipolarBusemann.Infrastructure.Brownian.w4B 0 (t (Fin.last k)) ω| := by
          rw [mul_one]
          exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  · obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max (wgt (limPar y t) (planarPath W.rho ω)) 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    unfold Fn Fw
    have : max (wgt (limPar y t) (planarPath W.rho ω)) 0 ≤ (m : ℝ) :=
      hm₀.trans (by exact_mod_cast hm)
    rw [min_eq_left this]

end BipolarBusemann.Internal.Walk
