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
public import BipolarBusemann.Frozen.KMSW.tauR

/-!
# `eventR`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The event `E(r) = {L(n) ≥ 0 for all n ∈ [0, τ_r] ∩ ℤ}` of (2.15) (`paper.txt:L1215-1217`); if
`τ_r = ⊤` the condition is read for all `n ∈ ℕ`. -/
def eventR (r : ℕ) : Set (ℤ → Step) :=
  {ξ | ∀ n : ℕ, (n : ℕ∞) ≤ tauR r ξ → 0 ≤ (Zwalk ξ n).1}

end BipolarBusemann

end

end
