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
public import BipolarBusemann.Frozen.Infinite.lamId

/-!
# `IsActiveEdge`: The edge with id `e` is a
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge with id `e` is a (non-missing) edge `λ_k` of the half-plane map `m_{0,∞}` built from `ζ`: the
edges of `m_{0,∞}` are exactly `{λ_k : k ≥ 0}` (`paper.txt:L847-856`, `paper.txt:L968-969`); the other
edge ids are the missing edges of the boundary `∂^L m_{0,∞}`. -/
def IsActiveEdge (ζ : ℕ → Step) (e : ℕ) : Prop := ∃ k, lamId ζ k = e

end BipolarBusemann

end

end
