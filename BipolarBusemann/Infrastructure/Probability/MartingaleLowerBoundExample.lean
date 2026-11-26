/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Probability.MartingaleLowerBound
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Non-vacuity of `martingale_lower_deviation`

I.i.d. fair signs `ξ j ω = ±1` on `ℕ → Bool` (product of uniform measures) with the filtration
`ℱ j = σ(ξ i, i < j)` satisfy every hypothesis of `martingale_lower_deviation` with
`V = C = v = η = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ENNReal
open BipolarBusemann.Infrastructure.Probability

namespace BipolarBusemann.Infrastructure.Probability.MartingaleExample

def sgn : Bool → ℝ := fun b => if b then 1 else -1

noncomputable def pmfB : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [Fintype.sum_bool, ENNReal.mul_inv_cancel])

noncomputable def ν : Measure Bool := pmfB.toMeasure

instance : IsProbabilityMeasure ν := by unfold ν; infer_instance

noncomputable def μs : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure μs := by unfold μs; infer_instance

def ξs (j : ℕ) (ω : ℕ → Bool) : ℝ := sgn (ω j)

lemma measurable_ξs (j : ℕ) : Measurable (ξs j) :=
  (measurable_of_finite sgn).comp (measurable_pi_apply j)

noncomputable def ℱs : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq j := ⨆ i ∈ Set.Iio j, MeasurableSpace.comap (ξs i) inferInstance
  mono' := fun a b hab => iSup₂_le fun i hi => le_iSup₂_of_le i (lt_of_lt_of_le hi hab) le_rfl
  le' := fun j => iSup₂_le fun i _ => (measurable_ξs i).comap_le

lemma integral_ξs (j : ℕ) : ∫ ω, ξs j ω ∂μs = 0 := by
  have h1 : ∫ ω, ξs j ω ∂μs = ∫ x, sgn x ∂ν := by
    have := Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν) j
    calc ∫ ω, ξs j ω ∂μs = ∫ y, sgn y ∂(μs.map (fun x => x j)) :=
          (integral_map (measurable_pi_apply j).aemeasurable
            (measurable_of_finite sgn).aestronglyMeasurable).symm
      _ = ∫ x, sgn x ∂ν := by unfold μs; rw [this]
  rw [h1]
  unfold ν
  rw [PMF.integral_eq_sum]
  simp [tsum_fintype, Fintype.sum_bool, pmfB, sgn]

lemma iIndepFun_ξs : iIndepFun ξs μs := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => sgn)
    (fun _ => measurable_of_finite sgn)
  exact this

lemma sq_ξs (j : ℕ) (ω : ℕ → Bool) : ξs j ω ^ 2 = 1 := by
  unfold ξs sgn; split_ifs <;> norm_num

lemma abs_ξs (j : ℕ) (ω : ℕ → Bool) : |ξs j ω| = 1 := by
  unfold ξs sgn; split_ifs <;> norm_num

lemma condExp_ξs (j : ℕ) : μs[ξs j | ℱs j] =ᵐ[μs] 0 := by
  have hindep : Indep (MeasurableSpace.comap (ξs j) inferInstance) (ℱs j) μs := by
    have := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ξs i) (inferInstance : MeasurableSpace ℝ))
      (fun i => (measurable_ξs i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 iIndepFun_ξs)
      (S := {j}) (T := Set.Iio j) (by simp)
    have h2 : (⨆ i ∈ ({j} : Set ℕ), MeasurableSpace.comap (ξs i) (inferInstance : MeasurableSpace ℝ))
        = MeasurableSpace.comap (ξs j) inferInstance := by simp
    rw [h2] at this
    exact this
  have h := condExp_indep_eq (μ := μs) (f := ξs j) (measurable_ξs j).comap_le (ℱs.le j)
    (comap_measurable (ξs j)).stronglyMeasurable hindep
  filter_upwards [h] with ω hω
  rw [hω, integral_ξs]; rfl

/-- Non-vacuity: i.i.d. fair signs satisfy all hypotheses of `martingale_lower_deviation`. -/
theorem example_lower_deviation :
    ∃ c > 0, ∃ p > 0, ∃ n₁ : ℕ, ∀ n ≥ n₁,
      p ≤ μs.real {ω | ∑ j ∈ Finset.range n, ξs j ω ≤ -c * Real.sqrt n} := by
  refine martingale_lower_deviation (V := 1) (C := 1) (η := 1) (v := 1) ℱs ?_ one_pos ?_ ?_ ?_ ?_
    one_pos one_pos ⟨0, fun n _ => ?_⟩
  · intro j
    exact (comap_measurable (ξs j)).mono (le_iSup₂_of_le j (Set.mem_Iio.2 (Nat.lt_succ_self j)) le_rfl) le_rfl |>.stronglyMeasurable
  · intro j; simp [abs_ξs]
  · exact condExp_ξs
  · intro j
    simp only [sq_ξs]
    rw [condExp_const (ℱs.le j)]
  · intro j
    simp only [abs_ξs, Real.one_rpow]
    rw [condExp_const (ℱs.le j)]
  · simp [sq_ξs]

end BipolarBusemann.Infrastructure.Probability.MartingaleExample
