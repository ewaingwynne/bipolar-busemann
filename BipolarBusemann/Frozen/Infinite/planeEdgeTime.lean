/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.edgeTime

/-!
# `planeEdgeTime`: The time `a + i` of the edge with id `e` of the stage maps started at `a`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The time `a + i` of the edge with id `e` of the stage maps started at `a`: the edge `λ_{a+i}` having this id, among the
first `k + 1` stages; `none` if `e` is not (yet) an active edge.  Edges of the maps `m_{a,·}` are compared across
starting times through their times (Definition 2.9). -/
def planeEdgeTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (e : ℕ) : Option ℤ :=
  (edgeTime (shiftSeq ξ a) k e).map fun i => a + (i : ℤ)

end BipolarBusemann

end

end
