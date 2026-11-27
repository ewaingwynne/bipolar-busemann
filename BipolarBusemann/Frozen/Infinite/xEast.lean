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
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.EastOut

/-!
# `xEast`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `x_{i+1}`, `i ≥ 0`: the `i`-th (from `0`) of the boundary vertices east of `λ_0^-` that have an outgoing
edge in `M_{0,∞}`, in directed order (`paper.txt:L372-381`); `none` exactly when fewer than `i + 1` exist.
Almost surely every vertex of the right boundary has an outgoing edge (`paper.txt:L376-381`), so the
filter does not change the enumeration there, and `x_1 = λ_0^+`. -/
def xEast (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, EastOut ζ t ∧ Nat.count (EastOut ζ) t = i then eastVtx ζ h.choose else none

end BipolarBusemann

end

end
