module

public import BipolarBusemann.Internal.Walk.CondIdentFdd

/-!
# Steps V4 + V5: convergence in distribution of the conditioned polygonal walk (packets IP4, IP5)

`tendstoInDistribution_polyDiffusive_Phat`: under `P̂_{(0,0)}`, the polygonal interpolation
`polyDiffusive W n` of the rescaled walk converges in distribution in `C(ℝ≥0, ℝ × ℝ)` to
`conditionedLimitPath W.rho B` (as the continuous map `conditionedLimitPathC`), for four independent
Brownian motions `B` with continuous paths.  The proof is `tendstoInDistribution_of_tight_fdd`:
tightness is `isTightMeasureSet_polyDiffusive_Phat` (V4) and finite-dimensional convergence is
`tendsto_integral_poly_fdd` (V5), tested against bounded Lipschitz functions.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.Donsker BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The frozen `conditionedLimitPath` as a continuous map `ℝ≥0 → ℝ × ℝ`. -/
def conditionedLimitPathC {Ω' : Type*} (ρ : ℝ) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ j ω, Continuous fun t => B j t ω) (ω : Ω') : C(ℝ≥0, ℝ × ℝ) where
  toFun := conditionedLimitPath ρ B ω
  continuous_toFun := by
    unfold conditionedLimitPath
    have h0 := hcont 0 ω
    have h1 := hcont 1 ω
    have h2 := hcont 2 ω
    have h3 := hcont 3 ω
    have hs : Continuous fun t => Real.sqrt (B 0 t ω ^ 2 + B 1 t ω ^ 2 + B 2 t ω ^ 2) :=
      Real.continuous_sqrt.comp (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
    exact hs.prodMk ((hs.const_mul ρ).add (h3.const_mul _))

theorem conditionedLimitPathC_apply {Ω' : Type*} (ρ : ℝ) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ j ω, Continuous fun t => B j t ω) (ω : Ω') (t : ℝ≥0) :
    conditionedLimitPathC ρ B hcont ω t = conditionedLimitPath ρ B ω t := rfl

theorem measurable_conditionedLimitPathC {Ω' : Type*} [MeasurableSpace Ω'] (ρ : ℝ)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hm : ∀ j t, Measurable (B j t))
    (hcont : ∀ j ω, Continuous fun t => B j t ω) :
    Measurable (conditionedLimitPathC ρ B hcont) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  show Measurable fun ω => conditionedLimitPath ρ B ω t
  unfold conditionedLimitPath
  have hs : Measurable fun ω => Real.sqrt (B 0 t ω ^ 2 + B 1 t ω ^ 2 + B 2 t ω ^ 2) :=
    Real.continuous_sqrt.measurable.comp ((((hm 0 t).pow_const 2).add ((hm 1 t).pow_const 2)).add
      ((hm 2 t).pow_const 2))
  exact hs.prodMk ((hs.const_mul ρ).add ((hm 3 t).const_mul _))

/-- **Steps V4 + V5: the conditioned polygonal walk converges in distribution in `C(ℝ≥0, ℝ × ℝ)` to
`conditionedLimitPath`.**  Under `P̂_{(0,0)} = Phat W.nu Lstep 0`, the polygonal interpolation
`polyDiffusive W n` of the rescaled walk converges in distribution, in the topology of uniform
convergence on compact sets, to the continuous process `conditionedLimitPath ρ B` built from four
independent Brownian motions with continuous paths. -/
theorem tendstoInDistribution_polyDiffusive_Phat {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ j, IsPreBrownianReal (B j) P') (hind : iIndepFun (fun j ω t => B j t ω) P')
    (hm : ∀ j t, Measurable (B j t)) (hcont : ∀ j ω, Continuous fun t => B j t ω) :
    TendstoInDistribution (fun (n : ℕ) (ζ : ℕ → Step) ↦ polyDiffusive W n ζ) atTop
      (conditionedLimitPathC W.rho B hcont) (fun _ ↦ Phat W.nu Lstep 0) P' := by
  refine tendstoInDistribution_of_tight_fdd (P := Phat W.nu Lstep 0) (P' := P')
    (fun n ↦ polyDiffusive W n) (measurable_polyDiffusive W) _
    (measurable_conditionedLimitPathC W.rho B hm hcont) (isTightMeasureSet_polyDiffusive_Phat W) ?_
  intro k t ht ht0
  refine ⟨fun n ↦ ((measurable_gridVec_aux k t).comp (measurable_polyDiffusive W n)).aemeasurable,
    ((measurable_gridVec_aux k t).comp (measurable_conditionedLimitPathC W.rho B hm hcont)).aemeasurable,
    ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
  rintro f ⟨Cb, hCb⟩ ⟨L, hL⟩
  have hfm : Measurable f := hL.continuous.measurable
  have hmapn : ∀ n, ∫ x, f x ∂((Phat W.nu Lstep 0).map (gridVec k t ∘ polyDiffusive W n)) =
      ∫ ζ, f (gridVec k t (polyDiffusive W n ζ)) ∂(Phat W.nu Lstep 0) := fun n =>
    integral_map ((measurable_gridVec_aux k t).comp (measurable_polyDiffusive W n)).aemeasurable
      hfm.aestronglyMeasurable
  have hmapZ : ∫ x, f x ∂(P'.map (gridVec k t ∘ conditionedLimitPathC W.rho B hcont)) =
      ∫ ω, f (gridVec k t (conditionedLimitPathC W.rho B hcont ω)) ∂P' :=
    integral_map ((measurable_gridVec_aux k t).comp
      (measurable_conditionedLimitPathC W.rho B hm hcont)).aemeasurable hfm.aestronglyMeasurable
  show Tendsto (fun n ↦ ∫ x, f x ∂((Phat W.nu Lstep 0).map (gridVec k t ∘ polyDiffusive W n))) atTop
    (𝓝 (∫ x, f x ∂(P'.map (gridVec k t ∘ conditionedLimitPathC W.rho B hcont))))
  simp_rw [hmapn, hmapZ]
  rcases k with _ | k
  · have h : ∀ (g : C(ℝ≥0, ℝ × ℝ)), gridVec 0 t g = (fun i : Fin 0 => i.elim0) := fun g =>
      funext fun i => i.elim0
    simp only [h]
    simp
  · have hfC : ∀ z, |f z| ≤ |f 0| + Cb := fun z => by
      have := hCb z 0
      rw [Real.dist_eq] at this
      calc |f z| = |f z - f 0 + f 0| := by ring_nf
        _ ≤ |f z - f 0| + |f 0| := abs_add_le _ _
        _ ≤ Cb + |f 0| := by gcongr
        _ = |f 0| + Cb := by ring
    have hmono : Monotone fun j : Fin (k + 1) ↦ t ((j : ℕ) + 1) := fun i j hij ↦
      ht (by simpa using hij)
    exact tendsto_integral_poly_fdd W B hB hind hm hcont hmono hL hfC

end BipolarBusemann.Internal.Walk
