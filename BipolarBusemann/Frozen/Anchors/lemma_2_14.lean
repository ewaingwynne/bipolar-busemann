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
public import BipolarBusemann.Frozen.Walk.Weights_dual
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_mirror
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
import BipolarBusemann.Internal.Anchors.lemma_2_14

/-!
# `lemma_2_14`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.14 (`paper.txt:L1068-1070`; AUTO-4, AUTO-9; S2-P7: the statement is distributional): for any `μ` the law of the
infinite `Ω`-weighted bipolar-oriented planar map `(M_{-∞,∞}, λ_0)` and any `μ'` the law of the infinite `Ω*`-weighted one,
the image of `μ` under the reflection (`LocalMap.mirror`: the rotation is inverted, orientations kept) is `μ'`. -/
theorem lemma_2_14 (W : Weights) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ) (hμ' : W.dual.IsPlaneLaw μ') :
    μ.map LocalMap.mirror = μ' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_14 W μ μ' hμ hμ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
