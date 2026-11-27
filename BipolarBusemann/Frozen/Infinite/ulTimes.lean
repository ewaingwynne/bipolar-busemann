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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime

/-!
# `ulTimes`: The upper-left boundary `∂^L M_{a,a+k}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The upper-left boundary `∂^L M_{a,a+k}` (of the finite map built from `Z|[a,a+k]`) as a set of times of edges
`λ_t` (all its edges are non-missing edges `λ_t`, `a ≤ t ≤ a + k`).  The offset `k` replaces the end time (no truncation).
Source: `paper.txt:L970-985`. -/
def ulTimes (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Set ℤ :=
  {t | ∃ e ∈ (stage ξ a k).UL, planeEdgeTime ξ a k e = some t}

end BipolarBusemann

end

end
