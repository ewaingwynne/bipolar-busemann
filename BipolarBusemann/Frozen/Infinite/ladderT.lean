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
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.descTime

/-!
# `ladderT`: The strict descending ladder times `T_k`, `k ≥ 0`, of the first coordinate `L` of `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The strict descending ladder times `T_k`, `k ≥ 0`, of the first coordinate `L` of `ζ` ((3.1), `paper.txt:L1401-1407`):
`T_0 = 0`, `T_{k+1} = min {j > T_k : L(j) < -H_k}`; `none` when a time is infinite (the paper shows that
almost surely all `T_k` are finite). -/
def ladderT (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some 0
  | k + 1 => (ladderT ζ k).bind (descTime ζ)

end BipolarBusemann

end

end
