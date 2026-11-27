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
public import BipolarBusemann.Frozen.Infinite.faceSideHalf
public import BipolarBusemann.Frozen.Infinite.FaceAdjHalf

/-!
# `BetweenFacesHalf`: the faces between an infinite path and a barrier path
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of `M_{0,∞}` strictly between the infinite path with edge ids `P` and the barrier path with edge ids
`B` (both starting from the same vertex), on the left (`left = true`) or right (`left = false`) of `P`.  They
are the faces reachable by dual adjacency from a seed face, never crossing an edge of `P ∪ B` and never entering the
external face (`FaceAdjHalf ζ (P ∪ B)`).  The seed faces are those on the left (resp. right) of an edge of `P`
that is **not** in `B`: a stretch where `P` follows `B` seeds nothing, and when `P = B` the set is empty.
This implements the clause of Definition 3.5 "contained in the submap lying to the right (resp. left) of `p` and to
the left (resp. right) of the rightmost (resp. leftmost) directed path from `x`" (`paper.txt:L1590-1593`); the
`B`-clause is NOT implied for a start vertex off the external face (it is for starts on the external face), which the
earlier docstring of `IsQMostGeodesic` claimed.  Source: `paper.txt:L1586-1598`. -/
def BetweenFacesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {f | ∃ e ∈ P, e ∉ B ∧ ∃ f₀, faceSideHalf ζ e (!left) = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ (P ∪ B) x y ∨ FaceAdjHalf ζ (P ∪ B) y x) f₀ f}

end BipolarBusemann

end

end
