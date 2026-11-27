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
public import BipolarBusemann.Frozen.Infinite.faceSidePlane

/-!
# `faceLeftOf`: The face on the left of the edge `λ_t` of `M_{-∞,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The face on the left of the edge `λ_t` of `M_{-∞,∞}` (the time of the face step creating it; each edge of
`M_{-∞,∞}` has a face on each side).  Source: `paper.txt:L176-181`, `paper.txt:L661-678`. -/
def faceLeftOf (ξ : ℤ → Step) (t : ℤ) : Option ℤ := faceSidePlane ξ t false

end BipolarBusemann

end

end
