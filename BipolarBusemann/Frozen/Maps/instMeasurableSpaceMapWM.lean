/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.MapWM

/-!
# `instMeasurableSpaceMapWM`: The discrete σ-algebra on `MapWM`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete σ-algebra on `MapWM`.  Source: `paper.txt:L547-556`. -/
instance instMeasurableSpaceMapWM : MeasurableSpace MapWM := ⊤

end BipolarBusemann

end

end
