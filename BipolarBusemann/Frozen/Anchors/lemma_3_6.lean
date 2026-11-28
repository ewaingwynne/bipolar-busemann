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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic
import BipolarBusemann.Internal.Anchors.lemma_3_6

/-!
# `lemma_3_6`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 3.6 (`paper.txt:L1599-1603`): under `P̂_{(0,0)}`, almost surely, for each vertex `x` of the quadrant map there is a unique
leftmost XDP geodesic in the quadrant map from `x` to `∞` (`left = true`), and the same holds verbatim for the rightmost
one (`left = false`). -/
theorem lemma_3_6 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_3_6 W μ hμ xdp left
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
