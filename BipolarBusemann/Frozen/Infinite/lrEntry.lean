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
# `lrEntry`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The `m`-th edge (from the west, `m ≥ 0`) of the lower-right boundary `∂^R m_{0,k}` as `k → ∞`; the
edges of the lower-right boundaries increase to the right boundary `{λ_0} ∪ β_0^R` of `m_{0,∞}`
(Lemma 2.7(2), Lemma 2.13, `paper.txt:L868-876`, `paper.txt:L1479-1485, L1536-1540`); `none` if there is none. -/
def lrEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LR[m]?

end BipolarBusemann

end

end
