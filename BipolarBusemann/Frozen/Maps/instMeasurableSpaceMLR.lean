/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.MLR

/-!
# `instMeasurableSpaceMLR`: The discrete σ-algebra on `M_{ℓ,r}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete σ-algebra on `M_{ℓ,r}`.  Source: `paper.txt:L1179-1181`. -/
instance instMeasurableSpaceMLR (ℓ r : ℕ) : MeasurableSpace (MLR ℓ r) := ⊤

end BipolarBusemann

end

end
