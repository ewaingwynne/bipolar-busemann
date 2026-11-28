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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.qSideMap
import BipolarBusemann.Internal.Anchors.prop_3_7

/-!
# `prop_3_7`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 3.7 (`paper.txt:L1610-1620`; S3-P11): under `P̂_{(0,0)}`, with `P̂` the unique leftmost (`left = true`; rightmost,
`left = false`) XDP geodesic in the quadrant map from `λ̂_0^- = x_0` to `∞`, the submaps `M̂^L` and `M̂^R` of the quadrant map to
the left and right of `P̂` (including the vertices and edges of `P̂`) are independent.  They are random rooted maps, points
of `LocalMap` (undefined: `none`), both rooted at the tail dart of the first edge of `P̂` (so at the source `λ̂_0^-`) and
carrying the flags of the quadrant map (no missing edges). The first conjunct (AU-M1-anchors F-B): almost surely both sides are defined (`isSome`). -/
theorem prop_3_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_3_7 W μ hμ xdp left
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
