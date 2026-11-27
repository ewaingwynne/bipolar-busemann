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
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.RFMapOn_map
public import BipolarBusemann.Frozen.Local.rfSetoid
public import BipolarBusemann.Frozen.Local.BallClass

/-!
# `RFMapOn.cls`: The ball class of a rooted flagged rotation system on any finite dart type
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The ball class of a rooted flagged rotation system on any finite dart type (transport to `Fin |D|`).
Source: `paper.txt:L927`. -/
def RFMapOn.cls {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : BallClass :=
  Quotient.mk rfSetoid ⟨Fintype.card D, A.map (Fintype.equivFin D)⟩

end BipolarBusemann

end

end
