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
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Maps.Weights_lawMn
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.coneEvent
import BipolarBusemann.Internal.Anchors.cor_2_6

/-!
# `cor_2_6`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Corollary 2.6 (`paper.txt:L719-735`): for `n, ℓ, r ≥ 1` with `P[E(n, ℓ, r)] > 0`, conditionally on `E(n, ℓ, r)` the class
of the image of `Z|[0,n-1]` under the KMSW procedure has the law `lawMn` of Definition 1.3 (the class `c` has probability
`lawMn {c}`), the normalizing constant `C_{n,ℓ,r}` is positive and `C_{n,ℓ,r} = P[E(n, ℓ, r)] / c^{n-1}`. -/
theorem cor_2_6 (W : Weights) (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : 0 < W.lawZ (coneEvent n ℓ r)) :
    (∀ c : Mnlr n ℓ r,
      ProbabilityTheory.cond W.lawZ (coneEvent n ℓ r) {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
        W.lawMn n ℓ r {c}) ∧
    0 < W.massMn n ℓ r ∧ W.massMn n ℓ r = W.lawZ (coneEvent n ℓ r) / W.c ^ (n - 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.cor_2_6 W n ℓ r hn hℓ hr hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
