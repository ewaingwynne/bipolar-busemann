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
public import BipolarBusemann.Frozen.Infinite.BetweenFacesHalf

/-!
# `BetweenEdgesHalf`: the closed region between an infinite path and a barrier path
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edges (ids) of the closed region between `P` and the barrier `B`, on the left (`left = true`) or right
(`left = false`) of `P`: the edges of `P`, the edges of `B`, and the edges (present or missing) bounding a face of
`BetweenFacesHalf ζ P B left`.  Both bounding paths are included with their edges, as in Definition 3.5
("including the vertices and edges on these paths", `paper.txt:L1592-1593`).  Source: `paper.txt:L1586-1598`. -/
def BetweenEdgesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {e | e ∈ P ∨ e ∈ B ∨ ∃ f ∈ BetweenFacesHalf ζ P B left,
    faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}

end BipolarBusemann

end

end
