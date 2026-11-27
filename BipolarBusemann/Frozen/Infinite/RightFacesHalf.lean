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
# `RightFacesHalf`: The faces of `M_{0,∞}` strictly on the right of the infinite path with edge ids `P`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of `M_{0,∞}` strictly on the right of the infinite path with edge ids `P` (as `LeftFacesHalf`,
starting from the faces on the right of the edges of `P`).  Source: `paper.txt:L1586-1593`. -/
def RightFacesHalf (ζ : ℕ → Step) (P : Set ℕ) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f₀, faceSideHalf ζ e true = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) f₀ f}

end BipolarBusemann

end

end
