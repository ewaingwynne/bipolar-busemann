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
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.ballOfPlane

/-!
# `Weights.IsPlaneLaw`: `μ` is the law of the rooted whole-plane map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- `μ` is the law of the rooted whole-plane map `(M_{-∞,∞}, λ_0)` built from the bi-infinite walk (Definition 2.9,
`paper.txt:L868-876`; AUTO-9): the probability of every cylinder `{x | x.ball r = c}` under `μ` is the probability
under the walk law `lawZ` that the walk-built map exists and has this ball.  No mass is placed on "undefined" and no
`Measure.map` of a possibly non-measurable function is used. -/
def Weights.IsPlaneLaw (W : Weights) (μ : Measure LocalMap) : Prop :=
  ∀ (r : ℕ) (c : BallClass), μ {x : LocalMap | x.ball r = c} =
    W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r = c}

end BipolarBusemann

end

end
