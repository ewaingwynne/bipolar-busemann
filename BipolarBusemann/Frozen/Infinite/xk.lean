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
public import BipolarBusemann.Frozen.Infinite.xWest
public import BipolarBusemann.Frozen.Infinite.xEast

/-!
# `xk`: The boundary vertex `x_k`, `k ∈ ℤ`, of `M_{0,∞}` built from `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The boundary vertex `x_k`, `k ∈ ℤ`, of `M_{0,∞}` built from `ζ` (`paper.txt:L372-381`, `paper.txt:L372-381`): the
vertices on the boundary `β_0^R ∪ {λ_0} ∪ β_0^L` that have an outgoing edge, enumerated from west to east
with `x_0 = λ_0^-` and `x_1 = λ_0^+`.  `none` if the vertex does not exist (Theorem 1.6 asserts that
`xk ζ k` is `some _` for every `k ∈ ℤ` almost surely, AUTO-8). -/
def xk (ζ : ℕ → Step) (k : ℤ) : Option ℕ :=
  if 0 < k then xEast ζ (k - 1).toNat else xWest ζ (-k).toNat

end BipolarBusemann

end

end
