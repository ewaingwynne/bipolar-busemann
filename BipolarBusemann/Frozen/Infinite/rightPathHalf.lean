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
public import BipolarBusemann.Frozen.Infinite.rightOutHalf
public import BipolarBusemann.Frozen.Infinite.leftPathHalf

/-!
# `rightPathHalf`: The edge ids of the infinite rightmost directed path in the half-plane map `M_{0,∞}` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge ids of the infinite rightmost directed path in the half-plane map `M_{0,∞}` built from `ζ`
starting from the vertex `v`: the `(n+1)`-st edge, `n ≥ 0`, by iterating the rightmost outgoing edge
(`paper.txt:L316-333`; `β_n^R` of Lemma 2.13 for `ζ = shiftSeq ξ n`, `v = λ_n^+`). -/
def rightPathHalf (ζ : ℕ → Step) : ℕ → ℕ → Option ℕ
  | 0, v => rightOutHalf ζ v
  | n + 1, v => (rightOutHalf ζ v).bind fun e => (edgeEnd ζ e true).bind fun w => rightPathHalf ζ n w

end BipolarBusemann

end

end
