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
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.leftOutHalf

/-!
# `leftPathHalf`: The edge ids of the infinite leftmost directed path in the half-plane map `M_{0,∞}` built ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge ids of the infinite leftmost directed path in the half-plane map `M_{0,∞}` built from `ζ`
starting from the vertex `v`: the `(n+1)`-st edge, `n ≥ 0`, obtained by iterating the leftmost outgoing
edge (`paper.txt:L316-333`, `paper.txt:L437-444`; the path `β_0^V` for `v = x_0` and `β_{-1}^V` for
`v = x_{-1}` of Proposition 1.8, and `β_n` of (4.1) for `ζ = shiftSeq ξ n`, `v = λ_n^-`). -/
def leftPathHalf (ζ : ℕ → Step) : ℕ → ℕ → Option ℕ
  | 0, v => leftOutHalf ζ v
  | n + 1, v => (leftOutHalf ζ v).bind fun e => (edgeEnd ζ e true).bind fun w => leftPathHalf ζ n w

end BipolarBusemann

end

end
