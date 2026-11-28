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
public import BipolarBusemann.Frozen.Infinite.leftPathPlane
import BipolarBusemann.Internal.Anchors.lemma_2_15_left

/-!
# `lemma_2_15_left`: Lemma 2.15, leftmost case
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.15, leftmost case (`paper.txt:L1114-1118`): the same with the leftmost directed paths. -/
theorem lemma_2_15_left (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (leftPathPlane ξ n p).isSome) ∧ (∀ n : ℕ, (leftPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, leftPathPlane ξ (s + n) p = leftPathPlane ξ (t + n) q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_15_left W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
