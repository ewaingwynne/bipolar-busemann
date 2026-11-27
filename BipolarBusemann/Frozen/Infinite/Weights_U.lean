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
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Infinite.ladderH

/-!
# `Weights.U`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The renewal function `U(x) = ∑_{k ≥ 0} P_0[H_k ≤ x]`, `x ∈ ℝ≥0`, of the strict descending ladder heights of
`L|[0,∞)` under `P_0` = the law `lawN` of the walk started at `0` ((3.2), `paper.txt:L1413-1418`), in `ℝ≥0∞`;
the event `H_k ≤ x` includes `T_k < ∞`.  `U(0) = 1`. -/
def Weights.U (W : Weights) (x : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, W.lawN {ζ | ∃ h : ℤ, ladderH ζ k = some h ∧ (h : ℝ) ≤ (x : ℝ)}

end BipolarBusemann

end

end
