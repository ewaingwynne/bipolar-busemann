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
public import BipolarBusemann.Frozen.Infinite.faceRightOf
public import BipolarBusemann.Frozen.Infinite.FaceAdjPlane

/-!
# `RightFacesPlane`: The faces of `M_{-∞,∞}` strictly on the right of the bi-infinite path with edge times `P`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of `M_{-∞,∞}` strictly on the right of the bi-infinite path with edge times `P` (`paper.txt:L957-969`). -/
def RightFacesPlane (ξ : ℤ → Step) (P : Set ℤ) : Set ℤ :=
  {j | ∃ t ∈ P, ∃ j₀, faceRightOf ξ t = some j₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) j₀ j}

end BipolarBusemann

end

end
