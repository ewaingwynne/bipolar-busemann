module

public import BipolarBusemann.Infrastructure.Walk.Donsker.Max
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Block maximal inequality for an i.i.d. real sequence
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : ℕ → Ω → ℝ}

/-- A shifted i.i.d. sequence is i.i.d. -/
theorem iIndepFun_shift (hindep : iIndepFun ξ P) (c : ℕ) :
    iIndepFun (fun l ↦ ξ (c + l)) P :=
  hindep.precomp (g := fun l ↦ c + l) (add_right_injective c)

theorem charFun_map_sum_range {Y : ℕ → Ω → ℝ} {X0 : Ω → ℝ} (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) X0 P P) (m : ℕ) (u : ℝ) :
    charFun (P.map (fun ω ↦ ∑ l ∈ Finset.range m, Y l ω)) u = charFun (P.map X0) u ^ m := by
  have mY n := (hident n).aemeasurable_fst
  rw [(hY.restrict _).charFun_map_fun_finsetSum_eq_prod (fun _ _ ↦ mY _)]
  simp [fun i ↦ (hident i).map_eq]

/-- The law of a block sum does not depend on the position of the block. -/
theorem map_sum_range_shift (hindep : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (c m : ℕ) :
    P.map (fun ω ↦ ∑ l ∈ Finset.range m, ξ (c + l) ω) =
      P.map (fun ω ↦ ∑ l ∈ Finset.range m, ξ l ω) := by
  have h1 := iIndepFun_shift hindep c
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_map_sum_range h1 (fun i ↦ hident (c + i)) m u,
    charFun_map_sum_range hindep hident m u]

/-- Chebyshev bound for a block sum of an i.i.d. centred square integrable sequence. -/
theorem measure_block_sum_le {X0 : Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) X0 P P) (h0 : P[X0] = 0) (h2 : MemLp X0 2 P)
    (s : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    P {ω | x < |∑ l ∈ s, ξ l ω|} ≤ ENNReal.ofReal (s.card * Var[X0; P] / x ^ 2) := by
  have hmem : ∀ i, MemLp (ξ i) 2 P := fun i ↦ (hident i).memLp_iff.2 h2
  have hint : ∀ i, P[ξ i] = 0 := fun i ↦ by rw [(hident i).integral_eq, h0]
  have hmean : P[fun ω ↦ ∑ l ∈ s, ξ l ω] = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hmem i).integrable (by norm_num))]
    simp [hint]
  have hvar : Var[fun ω ↦ ∑ l ∈ s, ξ l ω; P] = s.card * Var[X0; P] := by
    have := IndepFun.variance_sum (μ := P) (s := s) (X := ξ) (fun i _ ↦ hmem i)
      (fun i _ j _ hij ↦ hindep.indepFun hij)
    rw [show (fun ω ↦ ∑ l ∈ s, ξ l ω) = ∑ l ∈ s, ξ l by ext ω; simp, this]
    rw [Finset.sum_congr rfl (fun i _ ↦ (hident i).variance_eq)]
    simp
  have hmemS : MemLp (fun ω ↦ ∑ l ∈ s, ξ l ω) 2 P :=
    memLp_finsetSum s (fun i _ ↦ hmem i)
  have hcheb := meas_ge_le_variance_div_sq hmemS hx
  rw [hmean, hvar] at hcheb
  refine le_trans (measure_mono fun ω hω ↦ ?_) hcheb
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  exact hω.le

/-- Ottaviani for a shifted block, reduced to the tail of the first block. -/
theorem block_max_le (hm : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : P[ξ 0] = 0) (h2 : MemLp (ξ 0) 2 P)
    (c m : ℕ) {x : ℝ} (hx : 0 < x) (hmv : (m : ℝ) * Var[ξ 0; P] ≤ x ^ 2 / 2) :
    P {ω | ∃ i ≤ m, x + x < |∑ l ∈ Finset.range i, ξ (c + l) ω|} ≤
      2 * P {ω | x < |∑ l ∈ Finset.range m, ξ l ω|} := by
  have hY := iIndepFun_shift hindep c
  have hident' : ∀ i, IdentDistrib (ξ (c + i)) (ξ 0) P P := fun i ↦ hident (c + i)
  set α : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) * Var[ξ 0; P] / x ^ 2) with hα
  have hα' : ∀ i ≤ m, P {ω | x < |∑ l ∈ Finset.Ico i m, ξ (c + l) ω|} ≤ α := by
    intro i hi
    refine (measure_block_sum_le hY hident' h0 h2 (Finset.Ico i m) hx).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    · exact variance_nonneg _ _
    · simp
  have hmain := ottaviani hY (fun i ↦ hm (c + i)) m (a := x) (b := x) (by linarith) α hα'
  have hhalf : α ≤ 2⁻¹ := by
    have h1 : (m : ℝ) * Var[ξ 0; P] / x ^ 2 ≤ 2⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc α ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h1
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hB := map_sum_range_shift hindep hident c m
  have hBm : P {ω | x < |∑ l ∈ Finset.range m, ξ (c + l) ω|} =
      P {ω | x < |∑ l ∈ Finset.range m, ξ l ω|} := by
    have hms : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt measurable_const
      continuous_abs.measurable
    have mS : ∀ c, Measurable fun ω ↦ ∑ l ∈ Finset.range m, ξ (c + l) ω :=
      fun c ↦ Finset.measurable_fun_sum _ fun l _ ↦ hm _
    have e1 := Measure.map_apply (μ := P) (mS c) hms
    have e2 := Measure.map_apply (μ := P) (mS 0) hms
    rw [hB] at e1
    simp only [zero_add] at e2
    exact e1.symm.trans e2
  rw [hBm] at hmain
  have h3 : 2⁻¹ ≤ 1 - α := by
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - α := tsub_le_tsub_left hhalf _
  have h4 : 2⁻¹ * P {ω | ∃ i ≤ m, x + x < |∑ l ∈ Finset.range i, ξ (c + l) ω|} ≤
      P {ω | x < |∑ l ∈ Finset.range m, ξ l ω|} :=
    (mul_le_mul_left h3 _).trans hmain
  exact (ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)).1 h4

end BipolarBusemann.Infrastructure.Walk.Donsker
