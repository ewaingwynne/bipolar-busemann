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

/-!
# `HalfPlane`: The vertex set of the half-plane map `M_{a,∞}` built from the step sequence `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The vertex set of the half-plane map `M_{a,∞}` built from the step sequence `ζ` (Definition 2.9,
`paper.txt:L847-876`): the vertex ids `ℕ`.  Ids not yet created are isolated and never used; every
vertex id is eventually created (`HalfPlane ζ` is only used through its quiver). -/
def HalfPlane (_ζ : ℕ → Step) : Type := ℕ

end BipolarBusemann

end

end
