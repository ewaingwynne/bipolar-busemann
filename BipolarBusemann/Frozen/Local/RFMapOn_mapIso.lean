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
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.RFMapOn_map

/-!
# `RFMapOn.mapIso`: The isomorphism `A ≅ A.map e`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The isomorphism `A ≅ A.map e`.  Source: `paper.txt:L927`. -/
def RFMapOn.mapIso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (e : D ≃ D') : RFIso A (A.map e) where
  e := e
  edgeInv d := by simp [RFMapOn.map, Equiv.permCongr_apply]
  rot d := by simp [RFMapOn.map, Equiv.permCongr_apply]
  missing d := by simp [RFMapOn.map]
  tail d := by simp [RFMapOn.map]
  root := rfl

end BipolarBusemann

end

end
