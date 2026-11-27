/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Weights_nu

/-!
# `instIsProbabilityMeasureNu`: `ν` is a probability measure
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `ν` is a probability measure (S1-P1: `∑ ω < ∞` follows from (1.5) because `a^{2+η} + b^{2+η} ≥ 2`
for `a, b ≥ 1`; the total mass is then `c (1 + ∑ ω) = 1`; `paper.txt:L236-251`). -/
instance instIsProbabilityMeasureNu (W : Weights) : IsProbabilityMeasure W.nu where
  measure_univ := by
    have hS : (∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top W.moment.ne ?_
      refine tsum_le_tsum fun p => ?_
      have h1 : (1 : ℝ≥0∞) ≤ ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + W.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [W.η_pos])
        exact_mod_cast p.1.pos
      have h2 : (1 : ℝ≥0∞) ≤ ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + W.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [W.η_pos])
        exact_mod_cast p.2.pos
      calc (W.ω p.1 p.2 : ℝ≥0∞) = 1 * (W.ω p.1 p.2 : ℝ≥0∞) := (one_mul _).symm
        _ ≤ 1 * (W.ω p.1 p.2 : ℝ≥0∞) + 1 * (W.ω p.1 p.2 : ℝ≥0∞) := le_self_add
        _ ≤ _ := by rw [← add_mul]; gcongr
    have hsum : ∑' s : Step, W.nuMass s = 1 := by
      let e : Unit ⊕ (ℕ × ℕ) ≃ Step :=
        { toFun := fun o => o.elim (fun _ => .east) fun p => .face p.1 p.2
          invFun := fun s => match s with | .east => Sum.inl Unit.unit | .face x y => Sum.inr (x, y)
          left_inv := by rintro (_ | ⟨x, y⟩) <;> rfl
          right_inv := by rintro (_ | ⟨x, y⟩) <;> rfl }
      let eqv : ℕ × ℕ ≃ ℕ+ × ℕ+ :=
        (Equiv.prodComm ℕ ℕ).trans (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm)
      rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      have h1 : ∑' p : ℕ × ℕ, W.nuMass (e (Sum.inr p)) = W.c * ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞) := by
        rw [← eqv.tsum_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rfl
      rw [h1]
      have h0 : ∑' i : Unit, W.nuMass (e (Sum.inl i)) = W.c := by
        rw [tsum_fintype]; simp [e, Weights.nuMass]
      rw [h0]
      have hne : (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by simpa using hS
      calc W.c + W.c * ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞)
          = W.c * (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞)) := by rw [mul_add, mul_one]
        _ = 1 := ENNReal.inv_mul_cancel (by simp) hne
    unfold Weights.nu
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum

end BipolarBusemann

end

end
