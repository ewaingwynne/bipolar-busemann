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

/-!
# `RFIso.trans`: The composition of isomorphisms of rooted flagged rotation systems
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The composition of isomorphisms of rooted flagged rotation systems.  Source: `paper.txt:L927`. -/
def RFIso.trans {D D' D'' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype D''] [DecidableEq D''] {A : RFMapOn D} {B : RFMapOn D'} {C : RFMapOn D''}
    (h : RFIso A B) (h' : RFIso B C) : RFIso A C where
  e := h.e.trans h'.e
  edgeInv d := by simp [h.edgeInv, h'.edgeInv]
  rot d := by simp [h.rot, h'.rot]
  missing d := by simp [h.missing, h'.missing]
  tail d := by simp [h.tail, h'.tail]
  root := by simp [h.root, h'.root]

end BipolarBusemann

end

end
