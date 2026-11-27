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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# `ulEntry`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `m`-th edge (from the west, `m ≥ 0`) of the upper-left boundary of `m_{0,k}`, as `k → ∞`: the edge
id that stays at position `m` of `∂^L m_{0,k}` for all large `k` (the edges of `∂^L m_{0,k}` that stay
form the left boundary of the quadrant map, S3-P5, `paper.txt:L1479-1485, L1536-1540`); `none` if there is none. -/
def ulEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).UL[m]?

end BipolarBusemann

end

end
