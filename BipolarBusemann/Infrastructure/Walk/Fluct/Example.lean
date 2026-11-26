/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Basic

/-!
# Non-vacuity of `SkipFreeStepLaw`

The uniform law on `{-1, 0, 1}` is a `SkipFreeStepLaw`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

/-- The uniform law on `{-1, 0, 1}`. -/
def uniformStepLaw : Measure ℤ :=
  (3 : ENNReal)⁻¹ • (Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 1)

theorem uniformStepLaw_apply (s : Set ℤ) :
    uniformStepLaw s = (3 : ENNReal)⁻¹ * ((s.indicator 1 (-1) + s.indicator 1 0) + s.indicator 1 1) := by
  simp [uniformStepLaw, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply']
  ring

theorem integrable_uniform (f : ℤ → ℝ) : Integrable f uniformStepLaw := by
  unfold uniformStepLaw
  refine Integrable.smul_measure ?_ (by norm_num)
  refine (Integrable.add_measure (Integrable.add_measure ?_ ?_) ?_) <;>
    exact integrable_dirac enorm_lt_top

theorem integral_uniform (f : ℤ → ℝ) :
    ∫ a, f a ∂uniformStepLaw = (f (-1) + f 0 + f 1) / 3 := by
  unfold uniformStepLaw
  rw [integral_smul_measure, integral_add_measure, integral_add_measure,
    integral_dirac, integral_dirac, integral_dirac]
  · simp; ring
  all_goals first
    | exact integrable_dirac enorm_lt_top
    | exact (integrable_dirac enorm_lt_top).add_measure (integrable_dirac enorm_lt_top)

instance : SkipFreeStepLaw uniformStepLaw where
  measure_univ := by
    rw [uniformStepLaw_apply]
    simp only [Set.indicator_univ, Pi.one_apply]
    rw [show (1 + 1 + 1 : ENNReal) = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  ae_le_one := by
    rw [ae_iff, uniformStepLaw_apply]
    simp
  pos_one := by
    rw [uniformStepLaw_apply]
    simp
  integrable_sq := integrable_uniform _
  integral_id := by
    rw [integral_uniform]; norm_num

end BipolarBusemann.Infrastructure.Walk.Fluct
