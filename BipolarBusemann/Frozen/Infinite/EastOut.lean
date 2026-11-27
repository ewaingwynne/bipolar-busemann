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
public import BipolarBusemann.Frozen.Infinite.HasOut

/-!
# `EastOut`: The `t`-th eastern boundary vertex exists, is not `λ_0^-` and has an outgoing edge in ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `t`-th eastern boundary vertex exists, is not `λ_0^-` and has an outgoing edge in `M_{0,∞}`
(`paper.txt:L372-381`). -/
def EastOut (ζ : ℕ → Step) (t : ℕ) : Prop := 1 ≤ t ∧ ∃ v, eastVtx ζ t = some v ∧ HasOut ζ v

end BipolarBusemann

end

end
