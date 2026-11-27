/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMapOn_Keep
public import BipolarBusemann.Frozen.Local.RFMapOn_ball
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.RFMapOn_cls

/-!
# `ballCls`: The class of the radius-`r` stub ball of a rooted flagged rotation system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in
/-- The class of the radius-`r` stub ball of a rooted flagged rotation system.  Source: `paper.txt:L927`
([BG25, Def. 3.8]; AUTO-6). -/
def ballCls {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) : BallClass :=
  (A.ball r).cls

end BipolarBusemann

end

end
