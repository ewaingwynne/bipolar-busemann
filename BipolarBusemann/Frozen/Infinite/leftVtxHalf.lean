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
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.leftOutHalf

/-!
# `leftVtxHalf`: The vertex ids `u_0 = v, u_1, …` of the leftmost directed path of `leftPathHalf ζ · v`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex ids `u_0 = v, u_1, …` of the leftmost directed path of `leftPathHalf ζ · v`: `u_k` is the
vertex reached after `k` edges.  `y_k = leftVtxHalf ζ x_0 k` and `z_k = leftVtxHalf ζ x_{-1} k` of
`paper.txt:L437-444`. -/
def leftVtxHalf (ζ : ℕ → Step) (v : ℕ) : ℕ → Option ℕ
  | 0 => some v
  | k + 1 => (leftVtxHalf ζ v k).bind fun u => (leftOutHalf ζ u).bind fun e => edgeEnd ζ e true

end BipolarBusemann

end

end
