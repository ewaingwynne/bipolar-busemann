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
public import BipolarBusemann.Frozen.Walk.Zwalk

/-!
# `tauR`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The hitting time `τ_r`: the smallest `n ∈ ℤ≥1` with `R(n) = -r` (Lemma 2.18, `paper.txt:L1211-1214`),
valued in `ℕ∞` (`⊤` if there is no such `n`; the paper shows `τ_r < ∞` almost surely). -/
def tauR (r : ℕ) (ξ : ℤ → Step) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ n).2 = -(r : ℤ)}, (n : ℕ∞)

end BipolarBusemann

end

end
