/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `coalescence?`: The smallest coalescence numbers
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The smallest coalescence numbers `(θ_k^-, θ_k)` of two infinite paths `p` (from `x_{k-1}`) and `q` (from `x_k`):
the componentwise smallest pair of natural numbers with `p (t + θ^-) = q (t + θ)` for all `t ≥ 0` ((4.4),
`paper.txt:L2458-2466`; the index shift by one is the paper's `t ∈ ℤ≥1`); `none` if there is no such pair or no smallest
pair. -/
def coalescence? (p q : ℕ → ℕ) : Option (ℕ × ℕ) := by
  classical
  exact if h : ∃ θ : ℕ × ℕ, (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2
    then some h.choose else none

end BipolarBusemann

end

end
