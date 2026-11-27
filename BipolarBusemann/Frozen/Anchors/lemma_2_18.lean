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
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.tauR
public import BipolarBusemann.Frozen.KMSW.eventR
import BipolarBusemann.Internal.Anchors.lemma_2_18

/-!
# `lemma_2_18`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.18 (`paper.txt:L1211-1226`): for `r ≥ 1`, conditionally on `E(r)` the image `M(r)` of `Z|[0,τ_r - 1]` under the KMSW
procedure lies in `M_r = ∪_ℓ M_{ℓ,r}` and has the law (2.16): the class `c ∈ M_{n,ℓ,r}` has probability
`c^{s(c)} ∏_{a,b} ω_{a,b}^{f_{a,b}(c)} / C_r` with `s(c) = n`, and `C_r = P[E(r)] ∈ (0, 1)`. -/
theorem lemma_2_18 (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    (0 < W.lawZ (eventR r) ∧ W.lawZ (eventR r) < 1) ∧
    (∀ (ℓ n : ℕ) (c : Mnlr n ℓ r),
      ProbabilityTheory.cond W.lawZ (eventR r)
        {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} =
        W.c ^ n * (weight W.ω c : ℝ≥0∞) / W.lawZ (eventR r)) ∧
    ProbabilityTheory.cond W.lawZ (eventR r)
      {ξ | ¬ ∃ (ℓ n : ℕ) (c : Mnlr n ℓ r) (k : ℕ), tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_18 W r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
