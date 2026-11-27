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
public import BipolarBusemann.Frozen.Infinite.evLimBot
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.edgeTime
public import BipolarBusemann.Frozen.Infinite.faceIdOfDart

/-!
# `faceSidePlane`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face on the right (`right = true`) or on the left (`right = false`) of the edge `λ_t` of the whole-plane
map, identified with the time of the step that creates it (the face-step `j` with the new active edge
`λ_j` on its left boundary); `none` if there is no such face.  Same double limit as `planeLim`.  Source:
`paper.txt:L661-678`, `paper.txt:L868-876`. -/
def faceSidePlane (ξ : ℤ → Step) (t : ℤ) (right : Bool) : Option ℤ :=
  evLimBot fun a => if a ≤ t then evLim (fun k =>
    (faceIdOfDart (stage ξ a k) (2 * lamId (shiftSeq ξ a) (t - a).toNat + if right then 1 else 0)).bind
      fun e => (edgeTime (shiftSeq ξ a) k e).map fun i => a + (i : ℤ)) else none

end BipolarBusemann

end

end
