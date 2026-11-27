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
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.FaceAdjPlane

/-!
# `LeftFacesPlane`: The faces of `M_{-∞,∞}` strictly on the left of the bi-infinite path with edge times `P`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The faces of `M_{-∞,∞}` strictly on the left of the bi-infinite path with edge times `P`: those reachable
by dual adjacency (`FaceAdjPlane` in either direction) from a face on the left of an edge of `P`.  This is
the "left part" of the simple path `β_n^L ∪ {λ_n} ∪ β_n^R` in `paper.txt:L957-969` (Lemma 2.13). -/
def LeftFacesPlane (ξ : ℤ → Step) (P : Set ℤ) : Set ℤ :=
  {j | ∃ t ∈ P, ∃ j₀, faceLeftOf ξ t = some j₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) j₀ j}

end BipolarBusemann

end

end
