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

/-!
# `FaceAdjHalf`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Adjacency of the (non-external) faces of `M_{0,∞}` across an edge `e` not in the set `P` of edge ids
(the faces on its left and right).  Source: `paper.txt:L1274-1279`, `paper.txt:L2105-2118`. -/
def FaceAdjHalf (ζ : ℕ → Step) (P : Set ℕ) (f f' : ℕ) : Prop :=
  ∃ e, e ∉ P ∧ faceSideHalf ζ e false = some f ∧ faceSideHalf ζ e true = some f'

end BipolarBusemann

end

end
