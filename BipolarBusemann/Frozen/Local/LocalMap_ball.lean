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
public import BipolarBusemann.Frozen.Local.RestrictRel
public import BipolarBusemann.Frozen.Local.LocalMap

/-!
# `LocalMap.ball`: The radius-`r` ball class of a point of `LocalMap`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The radius-`r` ball class of a point of `LocalMap`.  Source: `paper.txt:L927`. -/
def LocalMap.ball (r : ℕ) (x : LocalMap) : BallClass := x.1 r

end BipolarBusemann

end

end
