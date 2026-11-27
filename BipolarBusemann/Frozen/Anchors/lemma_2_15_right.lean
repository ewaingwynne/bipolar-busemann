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
public import BipolarBusemann.Frozen.Infinite.rightPathPlane
import BipolarBusemann.Internal.Anchors.lemma_2_15_right

/-!
# `lemma_2_15_right`: Lemma 2.15, rightmost case
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.15, rightmost case (`paper.txt:L1114-1118`; S2-P8: enumeration of the edges of a path from `0`): almost surely, for
all vertices `x, y` of `M_{-∞,∞}` (given by representatives `(j, σ)` of their classes), the rightmost directed paths `P_x^R`,
`P_y^R` from `x`, `y` to `∞` exist and merge: there are `s, t ∈ ℤ≥0` with `P_x^R(s + n) = P_y^R(t + n)` for all `n ∈ ℤ≥0`. -/
theorem lemma_2_15_right (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (rightPathPlane ξ n p).isSome) ∧ (∀ n : ℕ, (rightPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, rightPathPlane ξ (s + n) p = rightPathPlane ξ (t + n) q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_15_right W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
