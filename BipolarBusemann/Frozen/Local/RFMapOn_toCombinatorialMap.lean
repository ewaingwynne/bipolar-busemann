/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn

/-!
# `RFMapOn.toCombinatorialMap`: The underlying combinatorial map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The underlying combinatorial map (edge involution and rotation) of a rooted flagged rotation system; planarity of
`A` means genus zero of this combinatorial map.  Source: `paper.txt:L927`. -/
def RFMapOn.toCombinatorialMap {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : CombinatorialMap D where
  edgeInv := A.edgeInv
  edgeInv_invol := A.inv_invol
  edgeInv_ne := A.inv_ne
  rot := A.rot

end BipolarBusemann

end

end
