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

/-!
# `rfRootedAt`: The finite directed map with missing edges `M` as a rooted flagged rotation system, ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in
/-- The finite directed map with missing edges `M` as a rooted flagged rotation system, rooted at the dart
`d` (the tail dart of the root edge in all uses): same `edgeInv`, `rot`, flags (`decide`).  Source:
`paper.txt:L547-556`, `paper.txt:L927`. -/
def rfRootedAt {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : RFMap N where
  edgeInv := M.edgeInv
  inv_invol := M.edgeInv_invol
  inv_ne := M.edgeInv_ne
  rot := M.rot
  missing x := decide (M.missing x)
  tail x := decide (M.tail x)
  missing_inv x := by simpa using M.missing_edgeInv x
  tail_missing x h := by
    have h' : M.missing x := by simpa using h
    simpa using M.tail_missing x h'
  tail_inv x h := by
    have h' : ¬ M.missing x := by simpa using h
    have h2 := M.tail_iff x h'
    by_cases a : M.tail x <;> by_cases b : M.tail (M.edgeInv x) <;> simp_all
  root := d

end BipolarBusemann

end

end
