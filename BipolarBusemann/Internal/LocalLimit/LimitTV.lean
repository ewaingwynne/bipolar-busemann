/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.WindowConcentration

/-!
# Total variation controls window-pattern sets (packet LL-B5, deliverable 3, part 1)

`LOC-2` in total variation form controls the window law pattern by pattern.  Here, for a set `A` of
patterns, we bound the difference between the average probability that the window at a uniform
inside position lies in `A` and the product-law mass of `A` by the `ℓ¹` distance:

`|pSet ρ n w A - μ{window w 0 ∈ A}| ≤ ∑' a, |uniformWindowProb ρ n w a - ∏ ν{a i}|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BipolarBusemann.Infrastructure.BlockHoeffding
open BipolarBusemann.Internal.LocalLimit.Window
open scoped ENNReal

namespace BipolarBusemann.Internal.LocalLimit.Limit

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

/-- The probability that the window at a uniform start `j ∈ {0, …, n-1}` lies inside `[1, n-1]`
(`j + w < n`) and belongs to the pattern set `A`. -/
def pSet (ρ : Measure (ℤ → S)) (n w : ℕ) (A : Set (Fin w → S)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, if j + w < n then ρ.real {ξ | window w j ξ ∈ A} else 0

theorem hasSum_indicator_real {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] (m : Measure β) [IsProbabilityMeasure m] (B : Set β) :
    HasSum (fun b => B.indicator (fun b => m.real {b}) b) (m.real B) := by
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have h : (∑' b, B.indicator (fun b => m {b}) b) = m B := Measure.tsum_indicator_apply_singleton m B hB
  have hne : (∑' b, B.indicator (fun b => m {b}) b) ≠ ⊤ := by rw [h]; exact measure_ne_top _ _
  have hfin : ∀ b, B.indicator (fun b => m {b}) b ≠ ⊤ := fun b => by
    by_cases hb : b ∈ B <;> simp [Set.indicator, hb, measure_ne_top]
  have := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq hfin, h] at this
  have e : ∀ b, (B.indicator (fun b => m {b}) b).toReal = B.indicator (fun b => m.real {b}) b :=
    fun b => by by_cases hb : b ∈ B <;> simp [Set.indicator, hb, Measure.real]
  simp_rw [e] at this
  exact this

theorem hasSum_window_indicator (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ] (w : ℕ) (j : ℤ)
    (A : Set (Fin w → S)) :
    HasSum (fun a : Fin w → S => A.indicator (fun a => ρ.real (windowEvent w a j)) a)
      (ρ.real {ξ | window w j ξ ∈ A}) := by
  have : IsProbabilityMeasure (ρ.map (window w j)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_window w j).aemeasurable).2 inferInstance
  have h := hasSum_indicator_real (ρ.map (window w j)) A
  have hm : ∀ a : Fin w → S, (ρ.map (window w j)).real {a} = ρ.real (windowEvent w a j) := by
    intro a
    rw [Measure.real, Measure.map_apply (measurable_window w j) (measurableSet_singleton a)]
    rfl
  have hA : (ρ.map (window w j)).real A = ρ.real {ξ | window w j ξ ∈ A} := by
    rw [Measure.real, Measure.map_apply (measurable_window w j) ((Set.to_countable A).measurableSet)]
    rfl
  simpa only [hm, hA] using h

theorem hasSum_uniformWindowProb_indicator (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ]
    (n w : ℕ) (A : Set (Fin w → S)) :
    HasSum (fun a : Fin w → S => A.indicator (uniformWindowProb ρ n w) a) (pSet ρ n w A) := by
  have hj : ∀ j ∈ range n, HasSum (fun a : Fin w → S =>
      A.indicator (fun a => if j + w < n then ρ.real (windowEvent w a j) else 0) a)
      (if j + w < n then ρ.real {ξ | window w j ξ ∈ A} else 0) := by
    intro j _
    by_cases h : j + w < n
    · simpa only [h, if_true] using hasSum_window_indicator ρ w (j : ℤ) A
    · simpa only [h, if_false, Set.indicator_zero] using hasSum_zero
  have := (hasSum_sum hj).mul_left ((n : ℝ)⁻¹)
  have e : (fun a : Fin w → S => A.indicator (uniformWindowProb ρ n w) a) = fun a =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n,
        A.indicator (fun a => if j + w < n then ρ.real (windowEvent w a j) else 0) a := by
    ext a
    unfold uniformWindowProb
    by_cases ha : a ∈ A
    · simp only [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]
  rw [e]
  exact this

variable (ν : Measure S) [IsProbabilityMeasure ν]

theorem hasSum_prod_indicator (w : ℕ) (A : Set (Fin w → S)) :
    HasSum (fun a : Fin w → S => A.indicator (fun a => ∏ i, ν.real {a i}) a)
      ((Measure.infinitePi fun _ : ℤ => ν).real {ξ | window w 0 ξ ∈ A}) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have := hasSum_window_indicator μ w 0 A
  convert this using 2 with a
  by_cases ha : a ∈ A
  · simp only [Set.indicator_of_mem ha, hμ]
    rw [Measure.real, infinitePi_windowEvent, ENNReal.toReal_prod]
    rfl
  · simp [Set.indicator_of_notMem ha]

/-- **TV bound for pattern sets.** -/
theorem abs_pSet_sub_le (ρ : Measure (ℤ → S)) [IsProbabilityMeasure ρ] (n w : ℕ)
    (A : Set (Fin w → S)) :
    |pSet ρ n w A - (Measure.infinitePi fun _ : ℤ => ν).real {ξ | window w 0 ξ ∈ A}| ≤
      ∑' a : Fin w → S, |uniformWindowProb ρ n w a - ∏ i, ν.real {a i}| := by
  have hx := hasSum_uniformWindowProb_indicator ρ n w Set.univ
  have hp := hasSum_prodReal (ν := ν) w
  have hxA := hasSum_uniformWindowProb_indicator ρ n w A
  have hpA := hasSum_prod_indicator ν w A
  have hsum : Summable fun a : Fin w → S => |uniformWindowProb ρ n w a - ∏ i, ν.real {a i}| := by
    have hx' : Summable (uniformWindowProb ρ n w) := by
      simpa using hx.summable
    exact (hx'.sub hp.summable).abs
  have hd := hxA.sub hpA
  have hdA : (fun a : Fin w → S => A.indicator (uniformWindowProb ρ n w) a -
      A.indicator (fun a => ∏ i, ν.real {a i}) a) =
      A.indicator (fun a => uniformWindowProb ρ n w a - ∏ i, ν.real {a i}) := by
    ext a
    by_cases ha : a ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha]
  rw [hdA] at hd
  rw [← hd.tsum_eq]
  calc |∑' a, A.indicator (fun a => uniformWindowProb ρ n w a - ∏ i, ν.real {a i}) a|
      ≤ ∑' a, |A.indicator (fun a => uniformWindowProb ρ n w a - ∏ i, ν.real {a i}) a| := by
        have := norm_tsum_le_tsum_norm (f := fun a => A.indicator
          (fun a => uniformWindowProb ρ n w a - ∏ i, ν.real {a i}) a) (by
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hsum
            by_cases ha : a ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha])
        simpa using this
    _ ≤ _ := by
        refine Summable.tsum_le_tsum (fun a => ?_) ?_ hsum
        · by_cases ha : a ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha]
        · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) hsum
          by_cases ha : a ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha]

theorem real_window_eq (w : ℕ) (j : ℤ) (A : Set (Fin w → S)) :
    (Measure.infinitePi fun _ : ℤ => ν).real {ξ | window w j ξ ∈ A} =
      (Measure.infinitePi fun _ : Fin w => ν).real A := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have h := congrArg (fun m => m A) (map_window (ν := ν) w j)
  simp only [Measure.map_apply (measurable_window w j) hA] at h
  rw [Measure.real, Measure.real]
  exact congrArg ENNReal.toReal h

end BipolarBusemann.Internal.LocalLimit.Limit

end
