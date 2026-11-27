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
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.IsBallAtSub
public import BipolarBusemann.Frozen.Local.localOfRel

/-!
# `ballOfSub`: The infinite rooted map obtained from the restriction of the half-plane map `M_{0,∞}` ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The infinite rooted map obtained from the restriction of the half-plane map `M_{0,∞}` built from `ζ` to the
edges with ids in `D`, with the edges `Xm` flagged missing and rooted at the tail dart of the edge with id `e0`:
its radius-`r` ball is the ball of the stage restriction for all large `k` (AUTO-9); `none` if there is
no such point or it is not unique.  The flags of the missing edges of `M_{0,∞}` come from the stage. -/
def ballOfSub (ζ : ℕ → Step) (D Xm : Set ℕ) (e0 : ℕ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) c

end BipolarBusemann

end

end
