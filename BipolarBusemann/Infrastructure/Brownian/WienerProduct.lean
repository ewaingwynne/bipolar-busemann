module

public import BipolarBusemann.Infrastructure.Brownian.Wiener
import Mathlib.Probability.Independence.Basic

/-!
# Four independent Brownian motions on one probability space (non-vacuity)

Packet IP2, Part A corollary.  The product `w4Measure` of four copies of the Wiener measure `wMeasure`
carries four independent Brownian motions `w4B j` (`IsBrownianReal`, everywhere continuous paths,
`w4B j 0 = 0`).  This is the non-vacuity of the hypotheses of `lemma_3_11` (the Brownian motions
`B 0, B 1, B 2, B 3` of `conditionedLimitPath`) and of the Brownian-triple hypotheses of
`besProcess_fdd`, `doob_fdd` and `orthogonal_doob_fdd`:
`exists_four_independent_bm`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- Sample space of four independent Brownian motions on `ℝ≥0`. -/
abbrev Wiener4 : Type := Fin 4 → WSpace

/-- The product of four copies of the Wiener measure `wMeasure`. -/
noncomputable def w4Measure : Measure Wiener4 := Measure.pi fun _ => wMeasure

instance : IsProbabilityMeasure w4Measure := by unfold w4Measure; infer_instance

/-- The `j`-th coordinate Brownian motion. -/
noncomputable def w4B (j : Fin 4) (t : ℝ≥0) (ω : Wiener4) : ℝ := wB t (ω j)

lemma hasLaw_w4_eval (j : Fin 4) : HasLaw (fun ω : Wiener4 => ω j) wMeasure w4Measure :=
  (measurePreserving_eval (fun _ : Fin 4 => wMeasure) j).hasLaw

theorem isBrownianReal_w4B (j : Fin 4) : IsBrownianReal (w4B j) w4Measure where
  hasLaw I := by
    have h := (isBrownianReal_wB.hasLaw I).comp (hasLaw_w4_eval j)
    exact h
  cont := Filter.Eventually.of_forall fun ω => continuous_wB (ω j)

theorem iIndepFun_w4B : iIndepFun (fun j ω t => w4B j t ω) w4Measure := by
  have := iIndepFun_pi (μ := fun _ : Fin 4 => wMeasure)
    (X := fun _ (ω : WSpace) (t : ℝ≥0) => wB t ω) (fun _ => measurable_wBPath.aemeasurable)
  exact this

lemma measurable_w4B (j : Fin 4) (t : ℝ≥0) : Measurable (w4B j t) :=
  (measurable_wB t).comp (measurable_pi_apply j)

lemma continuous_w4B (j : Fin 4) (ω : Wiener4) : Continuous (w4B j · ω) := continuous_wB (ω j)

lemma w4B_zero (j : Fin 4) (ω : Wiener4) : w4B j 0 ω = 0 := wB_zero (ω j)

/-- **Non-vacuity of the Brownian hypotheses**: four independent Brownian motions with everywhere
continuous paths, started at `0`, on one probability space. -/
theorem exists_four_independent_bm :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Fin 4 → ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ j, IsBrownianReal (B j) P) ∧
      iIndepFun (fun j ω t => B j t ω) P ∧ (∀ j ω, Continuous (B j · ω)) ∧
      (∀ j t, Measurable (B j t)) ∧ (∀ j ω, B j 0 ω = 0) :=
  ⟨Wiener4, inferInstance, w4Measure, w4B, inferInstance, isBrownianReal_w4B, iIndepFun_w4B,
    continuous_w4B, measurable_w4B, w4B_zero⟩

end

end BipolarBusemann.Infrastructure.Brownian
