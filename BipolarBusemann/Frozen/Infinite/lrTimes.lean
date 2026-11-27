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
# `lrTimes`: The lower-right boundary `∂^R M_{n,j}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The lower-right boundary `∂^R M_{n,j}` (of the finite map built from `Z|[n,j]`) as a set of times of edges `λ_t`.
Source: `paper.txt:L970-985`. -/
def lrTimes (ξ : ℤ → Step) (n : ℤ) (j : ℕ) : Set ℤ :=
  {t | ∃ e ∈ (stage ξ n j).LR, planeEdgeTime ξ n j e = some t}

end BipolarBusemann

end

end
