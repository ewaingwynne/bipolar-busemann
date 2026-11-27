/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instTopologicalSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
public import BipolarBusemann.Frozen.Local.Weights_lawMnRooted
import BipolarBusemann.Internal.Anchors.prop_2_11_limit

/-!
# `prop_2_11_limit`: Proposition 2.11, second statement
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 2.11, second statement (`paper.txt:L927-933`; AUTO-6, AUTO-9): there is one probability measure `μ` on
`LocalMap`, the law of the walk-built rooted map `(M_{-∞,∞}, λ_0)` (cylinder-characterized by `IsPlaneLaw`), such that for any
`ℓ, r ≥ 1` and any strictly increasing sequence `{n_k}` of positive integers satisfying the bound of the first statement
for some `c₁, c₂ > 0`, `α ∈ (0, 1)`, the laws `lawMnRooted (n_k) ℓ r` of the random map `M_{n_k}` rooted at a uniformly
chosen edge are probability measures converging to `μ` in the Benjamini-Schramm local topology.  In particular the limit
does not depend on `ℓ`, `r` and `{n_k}`. -/
theorem prop_2_11_limit (W : Weights) :
    ∃ μ : ProbabilityMeasure LocalMap, W.IsPlaneLaw (μ : Measure LocalMap) ∧
      ∀ (ℓ r : ℕ) (n : ℕ → ℕ), 1 ≤ ℓ → 1 ≤ r → StrictMono n → (∀ k, 1 ≤ n k) →
        (∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r)) →
        ∃ ν : ℕ → ProbabilityMeasure LocalMap,
          (∀ k, (ν k : Measure LocalMap) = W.lawMnRooted (n k) ℓ r) ∧ Tendsto ν atTop (𝓝 μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_2_11_limit W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
