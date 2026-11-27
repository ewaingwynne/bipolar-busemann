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
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
import BipolarBusemann.Internal.Anchors.lemma_2_19_leftmost

/-!
# `lemma_2_19_leftmost`: Lemma 2.19, leftmost case
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.19, leftmost case (`paper.txt:L1272-1285`; AUTO-12: the positive-total-weight premise `C_{ℓ,r} > 0` replaces
"`M_{ℓ,r}` is not empty"): for `XDP ∈ {LDP, SDP}` and `ℓ, r ≥ 1`, for the Boltzmann `Ω`-weighted map `M` (law `lawMLR`) with
the leftmost XDP geodesic `P` from its source to its sink, the submaps `M^L`, `M^R` to the left and right of `P` are
conditionally independent given the length `|P|`: for every `h` and all sets `A`, `B` of values,
`P[M^L ∈ A, M^R ∈ B | |P| = h] = P[M^L ∈ A | |P| = h] · P[M^R ∈ B | |P| = h]`. (AU-M1-anchors F-A: the first conjunct, a.s. `isSome` of `M^L`, `M^R`, `|P|`, states that they are objects, not `none`.) -/
theorem lemma_2_19_leftmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPart? xdp ω.2).isSome ∧ (rightPart? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A ∩ (fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_19_leftmost W xdp ℓ r hℓ hr hC
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
