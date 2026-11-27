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

/-!
# `HasOut`: The vertex id `v` has an outgoing edge in `M_{0,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex id `v` has an outgoing edge in `M_{0,∞}`: it is the initial vertex of some edge `λ_k`
(`paper.txt:L372-381`). -/
def HasOut (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ k, endId ζ k false = v

end BipolarBusemann

end

end
