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
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Frozen.Geodesic.leftPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.rightPartOfRightmost_opt
import BipolarBusemann.Internal.Anchors.lemma_2_19_rightmost

/-!
# `lemma_2_19_rightmost`: Lemma 2.19, rightmost case
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.19, rightmost case (`paper.txt:L1272-1279`: "the same result holds verbatim if `P` is the rightmost XDP geodesic"). (Same a.s. `isSome` conjunct as in the leftmost case, for the rightmost parts.) -/
theorem lemma_2_19_rightmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPartOfRightmost? xdp ω.2).isSome ∧ (rightPartOfRightmost? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A ∩
          (fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_19_rightmost W xdp ℓ r hℓ hr hC
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
