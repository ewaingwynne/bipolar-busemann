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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarBusemann.Internal.Anchors.thm_1_6

/-!
# `thm_1_6`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Theorem 1.6 (`paper.txt:L379-382`; AUTO-8, AUTO-3): for `XDP ∈ {LDP, SDP}`, almost surely every boundary vertex `x_k`,
`k ∈ ℤ`, of `M_{0,∞}` (built from the walk `Z|[0,∞)`, i.e. the increments `ξ 1, ξ 2, …`) exists, and the Busemann function of
`M_{0,∞}` along `{x_k}_{k ∈ ℤ}` exists in the sense of Definition 1.5.  The second conjunct STRENGTHENS the printed statement:
there is a measurable version `X` of the Busemann function (the hypotheses `hX`, `hB` of Theorem 1.7 are satisfiable); the paper
takes the existence of a measurable version for granted (BGW26a convention). -/
theorem thm_1_6 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.thm_1_6 W xdp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
