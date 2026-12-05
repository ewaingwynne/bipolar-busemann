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
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Frozen.Quadrant.sliceH
import BipolarBusemann.Internal.Anchors.lemma_4_12

/-!
# `lemma_4_12`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 4.12 (`paper.txt:L2686-2688`): for `XDP ∈ {LDP, SDP}` and `q ∈ {L, R}`, the slices `G^q_k`, `k ≥ 1`, are i.i.d., the
slices `H^q_k`, `k ≥ 1`, are i.i.d., and the two families `{G^q_k}_{k ≥ 1}` and `{H^q_k}_{k ≥ 1}` are independent. The first conjunct (AU-M1-anchors F-E): almost surely all slices `G^q_k`, `H^q_k`, `k ≥ 1`, are defined. -/
theorem lemma_4_12 (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧ (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_4_12 W xdp left
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
