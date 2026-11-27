/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights

/-!
# `Weights.dual`: The dual set of weights `Ω*` of
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The dual set of weights `Ω*` of (2.12): `ω*_{a,b} = ω_{b,a}` (`paper.txt:L1050-1059`).  The
fields (1.3)-(1.5) for `Ω*` are proved by the reindexing `Equiv.prodComm`. -/
def Weights.dual (W : Weights) : Weights where
  ω a b := W.ω b a
  η := W.η
  η_pos := W.η_pos
  nonDiag := by
    obtain ⟨a, b, h, h'⟩ := W.nonDiag
    exact ⟨b, a, h.symm, h'⟩
  sum_left := by
    rw [← W.sum_right, ← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
    rfl
  sum_right := by
    rw [← W.sum_left, ← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
    rfl
  moment := by
    have h := W.moment
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq] at h
    simpa [add_comm] using h

end BipolarBusemann

end

end
