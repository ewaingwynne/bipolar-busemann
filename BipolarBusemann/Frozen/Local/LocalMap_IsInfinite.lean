/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.RFMapOn_cls
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ball

/-!
# `LocalMap.IsInfinite`: A point of `LocalMap` is an infinite map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A point of `LocalMap` is an infinite map: the radius-`r` balls have unboundedly many darts.  Source: `paper.txt:L927`. -/
def LocalMap.IsInfinite (x : LocalMap) : Prop :=
  ∀ m : ℕ, ∃ (r N : ℕ) (A : RFMap N), A.cls = x.ball r ∧ m < N

end BipolarBusemann

end

end
