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
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.IsBallAtSub
public import BipolarBusemann.Frozen.Local.localOfRel

/-!
# `ballOfPlane`: The infinite rooted whole-plane map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The infinite rooted whole-plane map `(M_{-∞,∞}, λ_n)` built from the two-sided step sequence `ξ`
(Definition 2.9, `paper.txt:L868-876`, `paper.txt:L957-963`): its radius-`r` ball is the ball of the stage
`m_{a,a+k}` rooted at the tail dart of `λ_n` for all sufficiently negative `a` and then all large `k`
(AUTO-9); `none` if there is no such point or it is not unique. -/
def ballOfPlane (ξ : ℤ → Step) (n : ℤ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ a in Filter.atBot, ∀ᶠ k in Filter.atTop,
    IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (n - a).toNat) c

end BipolarBusemann

end

end
