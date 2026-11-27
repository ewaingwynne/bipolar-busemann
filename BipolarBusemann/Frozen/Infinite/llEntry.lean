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
# `llEntry`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `m`-th edge (counted from the east, `m ≥ 0`) of the lower-left boundary `∂^L m_{0,k}` as
`k → ∞`: the lower-left boundaries increase (Lemma 2.7(2)) to the left boundary `β_0^L` of `m_{0,∞}`,
whose edges are the missing edges of the half-plane map (`paper.txt:L868-876`); `none` if there is none. -/
def llEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LL.reverse[m]?

end BipolarBusemann

end

end
