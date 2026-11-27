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
public import BipolarBusemann.Frozen.Infinite.rightPathHalf

/-!
# `rightPathEdgesHalf`: the edge ids of the rightmost directed path from a vertex
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge ids of the rightmost directed path from the vertex `x` in `M_{0,∞}` (the edges `rightPathHalf ζ n x`,
`n ≥ 0`).  The barrier of Definition 3.5 for the leftmost geodesic (`paper.txt:L1586-1598`). -/
def rightPathEdgesHalf (ζ : ℕ → Step) (x : ℕ) : Set ℕ := {e | ∃ n, rightPathHalf ζ n x = some e}

end BipolarBusemann

end

end
