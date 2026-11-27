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
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Infinite.ladderT

/-!
# `ladderH`: The strict descending ladder heights
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The strict descending ladder heights `H_k = -L(T_k)`, `k ≥ 0`, of `L` ((3.1), `paper.txt:L1401-1407`); `none`
when `T_k` is infinite. -/
def ladderH (ζ : ℕ → Step) (k : ℕ) : Option ℤ := (ladderT ζ k).map fun t => -(ZwalkN ζ t).1

end BipolarBusemann

end

end
