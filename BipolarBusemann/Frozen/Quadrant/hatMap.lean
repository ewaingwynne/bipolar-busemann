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
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Quadrant.betaEdgesHalf

/-!
# `hatMap`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The quadrant submap `(M̂_{n,∞}, λ_n)` of `M_{n,∞}` (`paper.txt:L2148-2170`) for `ζ = shiftSeq ξ n`: the
vertices and (non-missing) edges of `M_{n,∞}` lying weakly to the right of `β_n^L ∪ β_n` (the left
boundary `β_n^L` being the boundary of `M_{n,∞}`), including `β_n`; rooted at the tail dart of `λ_n`.  No missing
edges. -/
def hatMap (ζ : ℕ → Step) : Option LocalMap :=
  ballOfSub ζ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} ∅ (lamId ζ 0)

end BipolarBusemann

end

end
