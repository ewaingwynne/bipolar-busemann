/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Regen
public import BipolarBusemann.Infrastructure.Walk.Fluct.Example

/-!
# Non-vacuity of the Lemma 3.12 / Proposition 3.3 hypotheses

The triangulation step law: `α = Fin 3` with the uniform law and
`(lstep, rstep) = (1, -1), (-1, 0), (0, 1)`.  We check `IsProbabilityMeasure`, `SkipFreeStepLaw`,
`RStepData` and the `(2 + 1)`-moment, so that `tsum_Phat_zero_A_inter_B` and
`ae_infinite_cutTimes` apply.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

/-- The uniform law on the three step types. -/
def triQ : Measure (Fin 3) :=
  (3 : ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

/-- The first coordinate `(1, -1), (-1, 0), (0, 1) ↦ 1, -1, 0`. -/
def triL : Fin 3 → ℤ := ![1, -1, 0]

/-- The second coordinate `-1, 0, 1`. -/
def triR : Fin 3 → ℤ := ![-1, 0, 1]

instance : IsProbabilityMeasure triQ := by
  constructor
  simp only [triQ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 + 1 + 1 : ENNReal) = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem triQ_map_triL : triQ.map triL = uniformStepLaw := by
  have hm : Measurable triL := measurable_of_countable _
  rw [triQ, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm, uniformStepLaw]
  have e0 : triL 0 = 1 := rfl
  have e1 : triL 1 = -1 := rfl
  have e2 : triL 2 = 0 := rfl
  rw [e0, e1, e2]
  congr 1
  ext s hs
  simp only [Measure.add_apply]
  ring
  exact hm.aemeasurable

instance : SkipFreeStepLaw (triQ.map triL) := by
  rw [triQ_map_triL]; infer_instance

theorem triR_data : RStepData triQ triL triR where
  eq_one_iff s := by fin_cases s <;> simp [triL, triR]
  nonneg s h := by fin_cases s <;> simp [triL, triR] at h ⊢
  integrable_rstep := Integrable.of_finite
  integral_rstep := by
    rw [integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_three, Measure.real, triQ, Measure.add_apply, triR]
  integrable_cD := Integrable.of_finite

theorem tri_moment : Integrable (fun s : Fin 3 => |(triR s : ℝ)| ^ (2 + (1 : ℝ))) triQ :=
  Integrable.of_finite

/-- Lemma 3.12 for the triangulation step law. -/
theorem tri_tsum : ∑' n : ℕ, Phat triQ triL 0 (Aset triR n ∩ Bset triL n) = ⊤ :=
  tsum_Phat_zero_A_inter_B triR_data one_pos tri_moment

/-- Proposition 3.3 (walk side) for the triangulation step law. -/
theorem tri_ae_infinite :
    ∀ᵐ ω ∂(Phat triQ triL 0), {n | ω ∈ Gs triL triR n}.Infinite :=
  ae_infinite_cutTimes triR_data one_pos tri_moment

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
