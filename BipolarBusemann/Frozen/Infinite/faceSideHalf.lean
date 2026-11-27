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
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.faceIdOfDart

/-!
# `faceSideHalf`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face on the right (`right = true`) or left (`right = false`) of the edge with id `e` in the half-plane
map `M_{0,∞}` built from `ζ`, identified with the id of the edge `λ_j` created with it; `none` if that side
of `e` is the external face.  Eventual value in `k`.  Source: `paper.txt:L661-678`, `paper.txt:L847-876`. -/
def faceSideHalf (ζ : ℕ → Step) (e : ℕ) (right : Bool) : Option ℕ :=
  evLim fun k => faceIdOfDart (stageN ζ k) (2 * e + if right then 1 else 0)

end BipolarBusemann

end

end
