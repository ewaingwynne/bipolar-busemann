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
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarBusemann.Internal.Anchors.prop_1_8_exists_y

/-!
# `prop_1_8_exists_y`: Proposition 1.8, existence for `{y_k}_{k ∈ ℤ≥0}`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 1.8, existence for `{y_k}_{k ∈ ℤ≥0}` (`paper.txt:L445-452`): for `XDP ∈ {LDP, SDP}`, almost surely the vertices
`y_k`, `k ≥ 0`, of the leftmost directed path `β_0^V` of `M_{0,∞}` from `x_0` to `∞` exist and the Busemann function `Y`
of `M_{0,∞}` along `{y_k}_{k ∈ ℤ≥0}` exists in the sense of Definition 1.5 (`K = ℤ≥0`).  The second conjunct STRENGTHENS the printed statement: there is a measurable version `Y` of the
Busemann function (the hypotheses of the other Proposition 1.8 anchors are satisfiable); the paper takes this for granted. -/
theorem prop_1_8_exists_y (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_1_8_exists_y W xdp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
