/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights

/-!
# `Weights.c`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The constant `c = (1 + ∑_{a,b ≥ 1} ω_{a,b})⁻¹` of (1.7) and (2.14), as an element of `ℝ≥0∞`
(`paper.txt:L238-240`, `paper.txt:L1196`).  By (1.5) the sum is finite, so `0 < c ≤ 1`
(S1-P1 / AUTO-7: the paper's "c < ∞" is read as `0 < c ≤ 1`). -/
def Weights.c (W : Weights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞))⁻¹

end BipolarBusemann

end

end
