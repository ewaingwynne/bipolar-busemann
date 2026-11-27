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
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.IsConeWalk
public import BipolarBusemann.Frozen.KMSW.ConeWalk
import BipolarBusemann.Internal.Anchors.thm_2_5

/-!
# `thm_2_5`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Theorem 2.5 (KMSW bijection; `paper.txt:L702-708`): for every `n, ℓ, r ≥ 1` the KMSW procedure restricts to a bijection
from the cone walks (`ConeWalk n ℓ r`) to the maps `M_{n,ℓ,r}`: every cone walk is sent to exactly one class
(`KReps (runSteps w)`), and every class is the image of exactly one cone walk. -/
theorem thm_2_5 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.thm_2_5 n ℓ r hn hℓ hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
