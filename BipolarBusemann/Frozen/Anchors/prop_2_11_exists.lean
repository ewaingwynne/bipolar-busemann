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
import BipolarBusemann.Internal.Anchors.prop_2_11_exists

/-!
# `prop_2_11_exists`: Proposition 2.11, first statement
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 2.11, first statement (`paper.txt:L918-926`): for some `ℓ, r ≥ 1` there is an infinite increasing sequence
`{n_k}` of distinct positive integers and constants `c₁, c₂ > 0`, `α ∈ (0, 1)` such that for all `k`, the event
`E(n_k, ℓ, r)` has probability at least `c₁ exp(-c₂ n_k^α)` (E-cand-2: the exponent is `n_k^α`; the sequence is indexed by
`k ≥ 0` instead of `k ≥ 1`). -/
theorem prop_2_11_exists (W : Weights) :
    ∃ ℓ r : ℕ, 1 ≤ ℓ ∧ 1 ≤ r ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_2_11_exists W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
