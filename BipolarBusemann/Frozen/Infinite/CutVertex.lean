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
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx

/-!
# `CutVertex`: A cut vertex of the quadrant map built from `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A cut vertex of the quadrant map built from `ζ` (Definition 3.2, `paper.txt:L1548-1552`, S3-P5): a vertex
on both the left boundary (`leftBdyVtx`) and the right boundary (the vertices `eastVtx ζ j` of
`{λ̂_0} ∪ β̂^R`, `λ̂_0^-` included), the boundaries being read off the eventual boundary lists. -/
def CutVertex (ζ : ℕ → Step) (v : ℕ) : Prop :=
  (∃ i, leftBdyVtx ζ i = some v) ∧ ∃ j, eastVtx ζ j = some v

end BipolarBusemann

end

end
