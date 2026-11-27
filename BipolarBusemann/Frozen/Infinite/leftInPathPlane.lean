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
public import BipolarBusemann.Frozen.Infinite.leftInPlane
public import BipolarBusemann.Frozen.Infinite.leftPathPlane

/-!
# `leftInPathPlane`: The times of the edges of the leftmost directed path in `M_{-∞,∞}` from `-∞` to the ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The times of the edges of the leftmost directed path in `M_{-∞,∞}` from `-∞` to the vertex `p`, listed
backwards from `p`: the `(n+1)`-st edge from the end, whose initial vertex is `(t, false)`
(`paper.txt:L324-333`). -/
def leftInPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ
  | 0, p => leftInPlane ξ p.1 p.2
  | n + 1, p => (leftInPlane ξ p.1 p.2).bind fun t => leftInPathPlane ξ n (t, false)

end BipolarBusemann

end

end
