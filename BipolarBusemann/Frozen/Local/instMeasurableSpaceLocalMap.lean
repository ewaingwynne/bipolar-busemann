/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instTopologicalSpaceLocalMap

/-!
# `instMeasurableSpaceLocalMap`: The Borel σ-algebra of `LocalMap`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The Borel σ-algebra of `LocalMap`.  Source: `paper.txt:L927`. -/
instance instMeasurableSpaceLocalMap : MeasurableSpace LocalMap := borel LocalMap

end BipolarBusemann

end

end
