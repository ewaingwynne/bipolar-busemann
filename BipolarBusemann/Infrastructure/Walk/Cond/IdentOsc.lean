module

public import Mathlib

/-!
# Lipschitz functionals of a path at grid times, controlled by an oscillation event (packet IP5)

If two grids `s, s'` of times in `[0, N]` are `δ`-close coordinatewise, and the path oscillation
event `{∃ a b ≤ N, |a - b| ≤ δ, ε < dist (Φ b) (Φ a)}` has probability `≤ η`, then the expectations
of an `L`-Lipschitz functional (bounded by `C`) at the two grids differ by at most `L ε + 2 C η`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace BipolarBusemann.Infrastructure.Walk.Cond

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ}

/-- **Lipschitz test functions of two paths close at all grid times.** -/
theorem abs_integral_sub_le_of_osc (Φ : Ω → C(ℝ≥0, ℝ × ℝ)) (hΦ : Measurable Φ)
    {F : (Fin k → ℝ × ℝ) → ℝ} {L : ℝ≥0} (hFL : LipschitzWith L F) {C : ℝ}
    (hFC : ∀ z, |F z| ≤ C) {N : ℕ} {δ ε η : ℝ} (s s' : Fin k → ℝ≥0)
    (hs : ∀ j, s j ≤ N) (hs' : ∀ j, s' j ≤ N) (hd : ∀ j, dist (s j) (s' j) ≤ δ)
    (hbad : μ {ω | ∃ a b : ℝ≥0, a ≤ N ∧ b ≤ N ∧ dist a b ≤ δ ∧ ε < dist (Φ ω b) (Φ ω a)} ≤
      ENNReal.ofReal η) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    |∫ ω, F (fun j => Φ ω (s j)) ∂μ - ∫ ω, F (fun j => Φ ω (s' j)) ∂μ| ≤ L * ε + 2 * C * η := by
  set B : Set Ω := {ω | ∃ a b : ℝ≥0, a ≤ N ∧ b ≤ N ∧ dist a b ≤ δ ∧ ε < dist (Φ ω b) (Φ ω a)}
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFC 0)
  have hm : ∀ u : Fin k → ℝ≥0, Measurable fun ω => F (fun j => Φ ω (u j)) := fun u =>
    hFL.continuous.measurable.comp (measurable_pi_iff.2 fun j =>
      (ContinuousMap.measurable_eval (u j)).comp hΦ)
  have hint : ∀ u : Fin k → ℝ≥0, Integrable (fun ω => F (fun j => Φ ω (u j))) μ := fun u =>
    Integrable.of_bound (hm u).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFC _)
  set B' := toMeasurable μ B with hB'
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable μ B
  have hμB' : μ B' = μ B := measure_toMeasurable B
  have hpt : ∀ ω, |F (fun j => Φ ω (s j)) - F (fun j => Φ ω (s' j))| ≤
      L * ε + 2 * C * B'.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : ω ∈ B'
    · rw [Set.indicator_of_mem h]
      have h1 := hFC (fun j => Φ ω (s j))
      have h2 := hFC (fun j => Φ ω (s' j))
      have : 0 ≤ (L : ℝ) * ε := by positivity
      calc _ ≤ |F (fun j => Φ ω (s j))| + |F (fun j => Φ ω (s' j))| := abs_sub _ _
        _ ≤ _ := by nlinarith
    · rw [Set.indicator_of_notMem h]
      have hωB : ω ∉ B := fun hh => h (subset_toMeasurable μ B hh)
      have hdist : dist (fun j => Φ ω (s j)) (fun j => Φ ω (s' j)) ≤ ε := by
        refine (dist_pi_le_iff hε).2 fun j => ?_
        by_contra hc
        push Not at hc
        exact hωB ⟨s' j, s j, hs' j, hs j, by rw [dist_comm]; exact hd j, hc⟩
      have := hFL.dist_le_mul (fun j => Φ ω (s j)) (fun j => Φ ω (s' j))
      rw [Real.dist_eq] at this
      calc _ ≤ L * dist (fun j => Φ ω (s j)) (fun j => Φ ω (s' j)) := this
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = _ := by ring
  have hRint : Integrable (fun ω => L * ε + 2 * C * B'.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hB'm).const_mul _)
  rw [← integral_sub (hint s) (hint s')]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hRint
    (Filter.Eventually.of_forall hpt)).trans ?_
  have e1 : ∫ ω, B'.indicator (fun _ => (1 : ℝ)) ω ∂μ = (μ B').toReal := by
    rw [integral_indicator_const _ hB'm]; simp [Measure.real]
  have e2 : ∫ ω, (L * ε + 2 * C * B'.indicator (fun _ => (1 : ℝ)) ω) ∂μ =
      L * ε + 2 * C * (μ B').toReal := by
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hB'm).const_mul _),
      integral_const_mul (2 * C), e1]
    simp
  rw [e2]
  have : (μ B').toReal ≤ η := by
    rw [hμB']; exact ENNReal.toReal_le_of_le_ofReal hη hbad
  nlinarith

end BipolarBusemann.Infrastructure.Walk.Cond
