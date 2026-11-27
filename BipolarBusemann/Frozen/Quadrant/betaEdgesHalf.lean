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
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.leftPathHalf

/-!
# `betaEdgesHalf`: The edges of `β_n`, the leftmost directed path in `M_{n,∞}` from `λ_n^-` to `∞`, for
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edges of `β_n`, the leftmost directed path in `M_{n,∞}` from `λ_n^-` to `∞`, for `ζ = shiftSeq ξ n`
((4.1), `paper.txt:L2105-2118`: `β_n` is also the leftmost path in `M_{n,∞}`). -/
def betaEdgesHalf (ζ : ℕ → Step) : Set ℕ := {e | ∃ i, leftPathHalf ζ i (endId ζ 0 false) = some e}

end BipolarBusemann

end

end
