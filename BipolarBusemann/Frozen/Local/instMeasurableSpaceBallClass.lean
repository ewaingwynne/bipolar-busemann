/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.BallClass

/-!
# `instMeasurableSpaceBallClass`: The discrete σ-algebra on the countable set of ball classes
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The discrete σ-algebra on the countable set of ball classes.  Source: `paper.txt:L927`. -/
instance instMeasurableSpaceBallClass : MeasurableSpace BallClass := ⊤

end BipolarBusemann

end

end
