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
public import BipolarBusemann.Frozen.KMSW.KState_init
public import BipolarBusemann.Frozen.KMSW.KState_step

/-!
# `stageN`: The stage `m_{0,k}` of the one-sided infinite KMSW procedure for the step sequence `ζ`, ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The stage `m_{0,k}` of the one-sided infinite KMSW procedure for the step sequence `ζ`, where `ζ i` is
the `(i+1)`-st increment `Z(i+1) - Z(i)` (Definition 2.9, `paper.txt:L847-856`): `stageN ζ 0` is the single
active edge `λ_0` and `stageN ζ (k+1)` is obtained from `stageN ζ k` by the step `ζ k`.  Edge `λ_k` is
the active edge of `stageN ζ k` (`lamId ζ k`). -/
def stageN (ζ : ℕ → Step) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stageN ζ k).step (ζ k)

end BipolarBusemann

end

end
