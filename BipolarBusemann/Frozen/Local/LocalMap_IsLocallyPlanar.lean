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
public import BipolarBusemann.Frozen.Local.RFMapOn_toCombinatorialMap

/-!
# `LocalMap.IsLocallyPlanar`: A point of `LocalMap` is locally planar
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A point of `LocalMap` is locally planar: every radius-`r` stub ball is (the class of) a connected rotation system of
Euler characteristic `2`.  This is the planarity of a locally finite infinite map in the local topology (AU-carriers-2 F3:
planarity of a limit is a separate statement; `paper.txt:L927`). -/
def LocalMap.IsLocallyPlanar (x : LocalMap) : Prop :=
  ∀ r : ℕ, ∃ (N : ℕ) (A : RFMap N), A.cls = x.ball r ∧ A.toCombinatorialMap.IsPlanar

end BipolarBusemann

end

end
