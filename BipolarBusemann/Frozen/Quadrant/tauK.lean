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
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.xk

/-!
# `tauK`: `τ_k = inf {n ≥ 0 : λ_n^- = x_k}`, `k ∈ ℤ` ((4.2), `paper.txt:L2236-2240`), for 
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `τ_k = inf {n ≥ 0 : λ_n^- = x_k}`, `k ∈ ℤ` ((4.2), `paper.txt:L2236-2240`), for the half-plane map `M_{0,∞}` built
from `ζ`: the least `n` such that the initial vertex of `λ_n` is `x_k`; `none` if `x_k` does not exist or is
never the initial vertex of an edge `λ_n`. -/
def tauK (ζ : ℕ → Step) (k : ℤ) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ v, xk ζ k = some v ∧ endId ζ n false = v then some (Nat.find h) else none

end BipolarBusemann

end

end
