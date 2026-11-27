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
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.HalfPlane

/-!
# `instQuiverHalfPlane`: The quiver of present directed edges of the half-plane map `M_{0,∞}` built from `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The quiver of present directed edges of the half-plane map `M_{0,∞}` built from `ζ`: the edges from
`v` to `w` are the ids `e` of edges `λ_k` (non-missing) with these initial and terminal vertices.
Missing edges are not part of the quiver.  Source: `paper.txt:L847-876`, `paper.txt:L112-117`. -/
instance instQuiverHalfPlane (ζ : ℕ → Step) : Quiver (HalfPlane ζ) where
  Hom v w := {e : ℕ // IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w}

end BipolarBusemann

end

end
