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
# `LeftFacesHalf`: The faces of the half-plane map `M_{0,∞}` strictly on the left of the infinite path from ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of the half-plane map `M_{0,∞}` strictly on the left of the infinite path from the boundary
with edge ids `P`: reachable by dual adjacency from a face on the left of an edge of `P`, never crossing
`P` and never entering the external face (the analogue of `LeftFaces` for infinite paths).  Source:
`paper.txt:L1586-1593`, `paper.txt:L2105-2118`. -/
def LeftFacesHalf (ζ : ℕ → Step) (P : Set ℕ) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f₀, faceSideHalf ζ e false = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) f₀ f}

end BipolarBusemann

end

end
