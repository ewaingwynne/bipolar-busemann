/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instTopologicalSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
public import BipolarBusemann.Frozen.Local.Weights_lawMnRooted
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Internal.LocalLimit.LimitCond
public import BipolarBusemann.Internal.LocalLimit.LimitConv

/-!
# Provider for `BipolarBusemann.prop_2_11_limit`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_2_11_limit.lean`
(Proposition 2.11, second statement: Benjamini-Schramm local limit of the Boltzmann maps).

Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

* The plane law `μ` exists unconditionally (`Limit.exists_isPlaneLaw`, the compatibility of balls
  `Limit.localMap_ball_compat` and the almost sure exhaustion of the plane map).
* For an admissible `(ℓ, r, n_k)`, the finite laws `lawMnRooted (n k) ℓ r` are probability measures
  (`Limit.isProbabilityMeasure_lawMnRooted`: Theorem 2.5 and Corollary 2.6) whose cylinder masses
  converge to those of `μ` (`Limit.tendsto_real_cyl`: Lemma DC, LOC-2 in total variation and
  `P(G_{K,r}) → 1`), hence converge weakly by DLQG1's `tendsto_iff_localCylinder`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann.Internal

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Limit

/-- Proposition 2.11, second statement: the provider of the frozen anchor. -/
theorem prop_2_11_limit (W : Weights) :
    ∃ μ : ProbabilityMeasure LocalMap, W.IsPlaneLaw (μ : Measure LocalMap) ∧
      ∀ (ℓ r : ℕ) (n : ℕ → ℕ), 1 ≤ ℓ → 1 ≤ r → StrictMono n → (∀ k, 1 ≤ n k) →
        (∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r)) →
        ∃ ν : ℕ → ProbabilityMeasure LocalMap,
          (∀ k, (ν k : Measure LocalMap) = W.lawMnRooted (n k) ℓ r) ∧ Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, hμ⟩ := exists_isPlaneLaw W
  refine ⟨μ, hμ, fun ℓ r n hℓ hr hn hn1 ⟨c₁, c₂, α, hc₁, hc₂, hα, hlow⟩ => ?_⟩
  have hP : ∀ k, W.lawZ (coneEvent (n k) ℓ r) ≠ 0 := fun k h0 => by
    have h1 := hlow k
    rw [h0] at h1
    have hpos : 0 < c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α)) := by positivity
    exact (ENNReal.ofReal_pos.2 hpos).ne' (le_zero_iff.1 h1)
  have hprob : ∀ k, IsProbabilityMeasure (W.lawMnRooted (n k) ℓ r) := fun k =>
    isProbabilityMeasure_lawMnRooted W (hn1 k) hℓ hr (hP k)
  refine ⟨fun k => ⟨W.lawMnRooted (n k) ℓ r, hprob k⟩, fun k => rfl, ?_⟩
  refine (DirectedDistances.Probability.tendsto_iff_localCylinder
    (fun r (x : LocalMap) => LocalMap.ball r x) localMap_ball_compat).2 fun r' c0 => ?_
  rw [← NNReal.tendsto_coe]
  have h := tendsto_real_cyl W hℓ hr n hn hn1 hc₁ hc₂ hα hlow
    (μ := (μ : Measure LocalMap)) hμ r' c0
  convert h using 2 <;> simp [ProbabilityMeasure.coeFn_def, Measure.real, ENNReal.coe_toNNReal_eq_toReal] <;> rfl

end BipolarBusemann.Internal

end

end
