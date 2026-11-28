/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Local.ballOfHalf
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.hatMap
public import BipolarBusemann.Frozen.Quadrant.hatMap_prime
import BipolarBusemann.Internal.Anchors.prop_4_1

/-!
# `prop_4_1`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 4.1 (`paper.txt:L2172-2176`): for each `n ∈ ℤ`, the maps `(M̂_{n,∞}, λ_n)` and `M̂'_{n,∞}` (built from the walk
`Z|[n,∞)`, i.e. `ζ = shiftSeq ξ n`; `hatMap`, `hatMap'`, with the roots and flags of S4-Q1) are independent; and
`(M̂_{n,∞}, λ_n)` is almost surely defined and has the law of the quadrant map `(M̂, λ̂_0)` (for any `μ` that is the law
`P̂_{(0,0)}`): for every `r` and ball class `c` the probability that its radius-`r` ball is `c` is the same. The added conjunct (AU-M1-anchors F-C): almost surely `hatMap'` is defined as well. -/
theorem prop_4_1 (W : Weights) (n : ℤ) :
    IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n)) (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) W.lawZ ∧
    (∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome) ∧
    (∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x) ∧
    ∀ μ : Measure (ℕ → Step), IsQuadrantLaw W 0 μ → ∀ (r : ℕ) (c : BallClass),
      W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} =
        μ {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_4_1 W n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
