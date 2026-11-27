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
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.faceLeftOf
public import BipolarBusemann.Frozen.Infinite.faceRightOf
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.RightFacesPlane
public import BipolarBusemann.Frozen.Infinite.pathTimes
import BipolarBusemann.Internal.Anchors.lemma_2_13_submap

/-!
# `lemma_2_13_submap`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.13, second part (`paper.txt:L979-985`): almost surely, for all `n ∈ ℤ`, `M_{n,∞}` (resp. `M_{-∞,n}`) is the submap of
`M_{-∞,∞}` of the vertices, edges and faces lying weakly to the left (resp. right) of `β_n^L ∪ {λ_n} ∪ β_n^R`, the edges of
`{λ_n} ∪ β_n^R` (resp. `{λ_n} ∪ β_n^L`) being edges of it and the edges of `β_n^L` (resp. `β_n^R`) missing.  In times: the faces
(face steps `j`) on the left of the path are exactly those with `j > n` and on the right those with `j ≤ n`; the edges of
`M_{n,∞}` are the path edges `{λ_n} ∪ β_n^R` together with the edges outside `β_n^L` bordering a face on the left, and these are
the `λ_t`, `t ≥ n`, with `β_n^L` at the times `< n` and `β_n^R` at the times `> n` (and symmetrically for `M_{-∞,n}`: the
`λ_t`, `t ≤ n`).  The vertices of a submap are the endpoints of its edges and of the path. -/
theorem lemma_2_13_submap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ Step.east} ∧
      RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ Step.east} ∧
      {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaL ξ n k = some t) ∧ ∃ j ∈ LeftFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaR ξ n k = some t) ∧ ∃ j ∈ RightFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      (∀ (k : ℕ+) (t : ℤ), betaL ξ n k = some t → t < n) ∧
      (∀ (k : ℕ+) (t : ℤ), betaR ξ n k = some t → n < t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_13_submap W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
