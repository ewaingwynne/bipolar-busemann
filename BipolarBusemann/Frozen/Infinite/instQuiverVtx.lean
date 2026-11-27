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
public import BipolarBusemann.Frozen.Infinite.Glue
public import BipolarBusemann.Frozen.Infinite.Vtx

/-!
# `instQuiverVtx`: The quiver of the whole-plane map `M_{-∞,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The quiver of the whole-plane map `M_{-∞,∞}`: the edges from `v` to `w` are the times `j ∈ ℤ` such
that `λ_j` goes from `v` to `w`.  Source: `paper.txt:L868-876`, `paper.txt:L957-963`. -/
instance instQuiverVtx (ξ : ℤ → Step) : Quiver (Vtx ξ) where
  Hom v w := {j : ℤ // Quot.mk _ (j, false) = v ∧ Quot.mk _ (j, true) = w}

end BipolarBusemann

end

end
