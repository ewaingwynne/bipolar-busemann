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
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
import BipolarBusemann.Internal.Anchors.exists_unique_quadrantLaw

/-!
# `exists_unique_quadrantLaw`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Definition 3.1 / (3.3)-(3.4) (`paper.txt:L1427-1446`; non-vacuity of `IsQuadrantLaw`): for every starting height `x ∈ ℤ≥0` there is
exactly one probability measure on the step sequences `ℕ → Step` that is the law of the first coordinate-conditioned walk
`Ẑ` under `P̂_{(x,y)}` (the h-transform (3.3)-(3.4)). -/
theorem exists_unique_quadrantLaw (W : Weights) (x : ℕ) :
    ∃! μ : Measure (ℕ → Step), IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.exists_unique_quadrantLaw W x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
