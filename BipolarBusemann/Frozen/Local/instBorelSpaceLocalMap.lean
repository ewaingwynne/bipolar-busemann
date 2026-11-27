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
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap

/-!
# `instBorelSpaceLocalMap`: `LocalMap` is a Borel space
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `LocalMap` is a Borel space.  Source: `paper.txt:L927`. -/
instance instBorelSpaceLocalMap : BorelSpace LocalMap := ⟨rfl⟩

end BipolarBusemann

end

end
