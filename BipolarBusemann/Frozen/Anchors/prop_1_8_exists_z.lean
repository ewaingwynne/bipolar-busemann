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
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarBusemann.Internal.Anchors.prop_1_8_exists_z

/-!
# `prop_1_8_exists_z`: Proposition 1.8, existence for `{z_k}_{k ∈ ℤ≥0}`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Proposition 1.8, existence for `{z_k}_{k ∈ ℤ≥0}` (`paper.txt:L484-486`): almost surely the vertices `z_k`, `k ≥ 0`, of the
leftmost directed path `β_{-1}^V` of `M_{0,∞}` from `x_{-1}` to `∞` exist and the Busemann function `Y_{-1}` of `M_{0,∞}` along
`{z_k}_{k ∈ ℤ≥0}` exists in the sense of Definition 1.5.  The second conjunct STRENGTHENS the printed statement: there is a measurable version `Y_{-1}` of the
Busemann function (the hypotheses of the other Proposition 1.8 anchors are satisfiable); the paper takes this for granted. -/
theorem prop_1_8_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.prop_1_8_exists_z W xdp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
