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
public import BipolarBusemann.Frozen.Infinite.westVtx
public import BipolarBusemann.Frozen.Infinite.WestOut

/-!
# `xWest`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `x_{-i}`, `i ≥ 0`: the `i`-th (from `0`) of the boundary vertices west of and including `λ_0^-` that have
an outgoing edge in `M_{0,∞}`, in directed order from east to west (`paper.txt:L372-381`, AUTO-3/S1-P8:
chain vertices without outgoing edges are skipped).  `Nat.count` pins the index, so the value is `none`
exactly when fewer than `i + 1` such vertices exist; no default vertex. -/
def xWest (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i then westVtx ζ h.choose else none

end BipolarBusemann

end

end
