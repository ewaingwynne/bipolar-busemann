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
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.shiftSeq

/-!
# `stage`: The stage `m_{a,a+k}` of the KMSW procedure for the two-sided step sequence `ξ` started ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The stage `m_{a,a+k}` of the KMSW procedure for the two-sided step sequence `ξ` started at time
`a ∈ ℤ` (Definition 2.9, `paper.txt:L847-861`): the first `k` steps `ξ (a+1), …, ξ (a+k)` applied to the
initial edge `λ_a`. -/
def stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : KState := stageN (shiftSeq ξ a) k

end BipolarBusemann

end

end
