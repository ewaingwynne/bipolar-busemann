/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.ballCls
public import BipolarBusemann.Frozen.KMSW.KSub

/-!
# `IsBallAtSub`: The radius-`r` ball class of the restriction of the map of the state `s` to the edges ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The radius-`r` ball class of the restriction of the map of the state `s` to the edges with ids in `D`
(`Xm` flagged missing, rooted at the dart `r0`) is `c`.  Source: `paper.txt:L927`, `paper.txt:L847-876`. -/
def IsBallAtSub (r : ℕ) (s : KState) (D Xm : Set ℕ) (r0 : ℕ) (c : BallClass) : Prop :=
  ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub s D Xm r0 A) ∧ ballCls A r = c

end BipolarBusemann

end

end
