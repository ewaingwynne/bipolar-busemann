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
public import BipolarBusemann.Frozen.KMSW.KState_active
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# `lamId`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id (index in the edge list) of the edge `λ_k`, `k ≥ 0`, in the maps built from `ζ`: the active
edge of `stageN ζ k`.  Ids are persistent, so this is also its id in every later stage.  Source:
`paper.txt:L847-856`, `paper.txt:L968-969`. -/
def lamId (ζ : ℕ → Step) (k : ℕ) : ℕ := (stageN ζ k).active

end BipolarBusemann

end

end
