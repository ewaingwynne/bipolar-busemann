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
public import BipolarBusemann.Frozen.Infinite.leftOutPlane

/-!
# `leftPathPlane`: The times of the edges of the leftmost directed path in `M_{-∞,∞}` from the vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The times of the edges of the leftmost directed path in `M_{-∞,∞}` from the vertex `p = [(j, σ)]` to
`∞`: the `(n+1)`-st edge, `n ≥ 0`, by iterating the leftmost outgoing edge, whose terminal vertex is
`(t, true)` (`paper.txt:L316-333`). -/
def leftPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ
  | 0, p => leftOutPlane ξ p.1 p.2
  | n + 1, p => (leftOutPlane ξ p.1 p.2).bind fun t => leftPathPlane ξ n (t, true)

end BipolarBusemann

end

end
