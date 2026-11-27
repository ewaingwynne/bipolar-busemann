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

/-!
# `RFMapOn.map`: The transport of a rooted flagged rotation system along a bijection of the dart sets
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The transport of a rooted flagged rotation system along a bijection of the dart sets.  Source:
`paper.txt:L927`. -/
def RFMapOn.map {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (e : D ≃ D') : RFMapOn D' where
  edgeInv := Equiv.permCongr e A.edgeInv
  inv_invol d' := by simp [Equiv.permCongr_apply, A.inv_invol]
  inv_ne d' h := by
    apply A.inv_ne (e.symm d')
    simpa [Equiv.permCongr_apply] using congrArg e.symm h
  rot := Equiv.permCongr e A.rot
  missing d' := A.missing (e.symm d')
  tail d' := A.tail (e.symm d')
  missing_inv d' := by simpa [Equiv.permCongr_apply] using A.missing_inv (e.symm d')
  tail_missing d' h := A.tail_missing _ h
  tail_inv d' h := by simpa [Equiv.permCongr_apply] using A.tail_inv (e.symm d') h
  root := e A.root

end BipolarBusemann

end

end
