/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.MAll

/-!
# `instMeasurableSpaceOptionMAll`: The discrete σ-algebra on `Option MAll`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete σ-algebra on `Option MAll`.  Source: `paper.txt:L1272-1285`. -/
instance instMeasurableSpaceOptionMAll : MeasurableSpace (Option MAll) := ⊤

end BipolarBusemann

end

end
