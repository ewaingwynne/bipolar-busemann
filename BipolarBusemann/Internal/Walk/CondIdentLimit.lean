module

public import BipolarBusemann.Internal.Walk.ComparisonUnif
public import BipolarBusemann.Internal.Walk.BesselConditioned

/-!
# The limit functional with a free starting point (packet IP5)

`condLimitPsi ρ P' B F τ y r = E[F((A^y_{τⱼ}, r + ρ (A^y_{τⱼ} - y) + √(1-ρ²) B³_{τⱼ})ⱼ)]`, where `A^y`
is BES(3) from `y` built from the Brownian triple `B⁰,B¹,B²`.  It is jointly continuous in
`(τ, y, r)` (`continuous_condLimitPsi`; the coupling `A^y_s = ‖y e₁ + W_s‖` makes the Feller property
and the entrance from `0` automatic), and at `(τ, 0, 0)` it is the expectation of the frozen
`conditionedLimitPath` (`condLimitPsi_zero`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Brownian (besProcess axisVec)

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The limit functional with a free starting point `(y, r)`:
`Ψ(τ, y, r) = E[F((A^y_{τⱼ}, r + ρ (A^y_{τⱼ} - y) + √(1-ρ²) B³_{τⱼ})ⱼ)]`. -/
def condLimitPsi (ρ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) {k : ℕ} (F : (Fin k → ℝ × ℝ) → ℝ) (τ : Fin k → ℝ≥0)
    (y r : ℝ) : ℝ :=
  ∫ ω', F (fun j ↦ (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω',
    r + ρ * (besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω' - y) +
      Real.sqrt (1 - ρ ^ 2) * B 3 (τ j) ω')) ∂P'

theorem condLimitPsi_eq_fdd (ρ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) {k : ℕ} (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (τ : Fin (k + 1) → ℝ≥0)
    (y r : ℝ) :
    condLimitPsi ρ P' B F τ y r =
      condLimitFdd ρ P' B τ (fun z ↦ F (fun j ↦ ((z j).1, (z j).2 + r))) y := by
  unfold condLimitPsi condLimitFdd
  congr 1
  funext ω'
  congr 1
  funext j
  refine Prod.ext rfl ?_
  simp only
  ring

theorem condLimitPsi_zero {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (ρ : ℝ) {k : ℕ} (F : (Fin k → ℝ × ℝ) → ℝ) (t : Fin k → ℝ≥0) :
    condLimitPsi ρ P' B F t 0 0 = ∫ ω', F (fun j ↦ conditionedLimitPath ρ B ω' (t j)) ∂P' := by
  unfold condLimitPsi
  congr 1
  funext ω'
  congr 1
  funext j
  rw [conditionedLimitPath_eq]
  refine Prod.ext rfl ?_
  simp only
  ring

/-- Joint continuity of `Ψ` in the grid, the starting level and the starting offset. -/
theorem continuous_condLimitPsi (ρ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hm : ∀ j t, Measurable (B j t))
    (hcont : ∀ j ω, Continuous fun t => B j t ω) {k : ℕ} {F : (Fin k → ℝ × ℝ) → ℝ}
    (hF : Continuous F) {C : ℝ} (hFC : ∀ z, |F z| ≤ C) :
    Continuous fun p : (Fin k → ℝ≥0) × ℝ × ℝ => condLimitPsi ρ P' B F p.1 p.2.1 p.2.2 := by
  unfold condLimitPsi
  have hA : ∀ (τ : Fin k → ℝ≥0) y j, Measurable fun ω' ↦
      besProcess (fun i : Fin 3 ↦ B i.castSucc) y (τ j) ω' := by
    intro τ y j
    show Measurable fun ω' ↦ Real.sqrt (∑ i : Fin 3, (axisVec y i + B i.castSucc (τ j) ω') ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      (((hm _ _).const_add _).pow_const 2))
  refine continuous_of_dominated (bound := fun _ ↦ C) (fun p ↦ ?_) (fun p ↦ ?_)
    (integrable_const _) ?_
  · refine (hF.measurable.comp ?_).aestronglyMeasurable
    refine measurable_pi_iff.2 fun j ↦ ?_
    exact (hA p.1 p.2.1 j).prodMk
      ((((hA p.1 p.2.1 j).sub_const p.2.1).const_mul ρ).const_add p.2.2 |>.add
        ((hm 3 _).const_mul _))
  · exact Filter.Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hFC _
  · refine Filter.Eventually.of_forall fun ω' ↦ hF.comp (continuous_pi fun j ↦ ?_)
    have hAc : Continuous fun p : (Fin k → ℝ≥0) × ℝ × ℝ =>
        besProcess (fun i : Fin 3 ↦ B i.castSucc) p.2.1 (p.1 j) ω' := by
      unfold besProcess axisVec
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
      refine Continuous.pow (Continuous.add ?_ ?_) 2
      · fin_cases i <;> simp <;> fun_prop
      · exact (hcont _ _).comp ((continuous_apply j).comp continuous_fst)
    refine hAc.prodMk ?_
    have hB3 : Continuous fun p : (Fin k → ℝ≥0) × ℝ × ℝ => B 3 (p.1 j) ω' :=
      (hcont 3 ω').comp ((continuous_apply j).comp continuous_fst)
    exact ((continuous_snd.comp continuous_snd).add ((hAc.sub (continuous_fst.comp continuous_snd)).const_mul ρ)).add (hB3.const_mul _)

end BipolarBusemann.Internal.Walk
