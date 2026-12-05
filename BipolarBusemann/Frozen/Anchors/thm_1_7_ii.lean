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
import BipolarBusemann.Internal.Anchors.thm_1_7_ii

/-!
# `thm_1_7_ii`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Theorem 1.7(ii) (`paper.txt:L399-415`; AUTO-5): the increments `X(k) - X(k-1)`, `k ≥ 1`, all have the same
distribution, and the increments `X(k) - X(k-1)`, `k ≤ 0`, all have the same distribution. -/
theorem thm_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.thm_1_7_ii W xdp X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
