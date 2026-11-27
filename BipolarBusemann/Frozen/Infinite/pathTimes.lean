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
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR

/-!
# `pathTimes`: The edge times of the bi-infinite simple path `β_n^L ∪ {λ_n} ∪ β_n^R` of `M_{-∞,∞}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The edge times of the bi-infinite simple path `β_n^L ∪ {λ_n} ∪ β_n^R` of `M_{-∞,∞}` (`paper.txt:L957-969`). -/
def pathTimes (ξ : ℤ → Step) (n : ℤ) : Set ℤ :=
  {t | t = n ∨ (∃ k : ℕ+, betaL ξ n k = some t) ∨ (∃ k : ℕ+, betaR ξ n k = some t)}

end BipolarBusemann

end

end
