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
public import BipolarBusemann.Frozen.Infinite.faceRightOf

/-!
# `FaceAdjPlane`: Adjacency of faces of `M_{-∞,∞}` across an edge `λ_t` not in the set `P` of edge times
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Adjacency of faces of `M_{-∞,∞}` across an edge `λ_t` not in the set `P` of edge times: the faces on
the left and on the right of `λ_t`.  Source: `paper.txt:L957-963`. -/
def FaceAdjPlane (ξ : ℤ → Step) (P : Set ℤ) (j j' : ℤ) : Prop :=
  ∃ t, t ∉ P ∧ faceLeftOf ξ t = some j ∧ faceRightOf ξ t = some j'

end BipolarBusemann

end

end
