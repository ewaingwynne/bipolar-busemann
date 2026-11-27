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
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime
public import BipolarBusemann.Frozen.Infinite.ulTimes
public import BipolarBusemann.Frozen.Infinite.urTimes
public import BipolarBusemann.Frozen.Infinite.lrTimes
import BipolarBusemann.Internal.Anchors.lemma_2_13_boundaries

/-!
# `lemma_2_13_boundaries`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 2.13, first part (`paper.txt:L970-978`, (2.11); S2-P3): almost surely, for all `n ∈ ℤ`: the lower-left boundaries
`∂^L M_{n,j}` and the upper-right boundaries `∂^R M_{-j,n}` are increasing sequences of sets none of which contains `λ_n`;
the lower-right boundaries `∂^R M_{n,j}` and the upper-left boundaries `∂^L M_{-j,n}` are increasing sequences of sets of
which every non-empty one contains `λ_n`; and `∂^L M_{n,j} ↑ β_n^L`, `∂^R M_{n,j} ↑ {λ_n} ∪ β_n^R`,
`∂^L M_{-j,n} ↑ {λ_n} ∪ β_n^L`, `∂^R M_{-j,n} ↑ β_n^R`.  Sets of edges of `M_{-∞,∞}` are sets of times (`ulTimes`, `urTimes`,
`lrTimes`); the missing edges of `∂^L M_{n,j}` (which are edges `λ_t`, `t < n`) are identified with `β_n^L` position by
position, the `k`-th edge from the east with `β_n^L(k)` (Definition 2.9); the identification is stated by three added clauses
(AU-M1-anchors F-F): every upper-right edge of `M_{-j,n}` becomes an edge (so `∂^R M_{-j,n} ⊆ β_n^R` and not only `⋃ ↑ β_n^R`);
the `k`-th lower-left edge of `M_{n,j}` from the east exists for large `j`; and the `k`-th edge of `∂^L M_{-j,n}` west of `λ_n`
has the time `β_n^L(k)` for all sufficiently negative start.  These clauses strengthen the printed (2.11) by making the
positional identification explicit. -/
theorem lemma_2_13_boundaries (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (Monotone (fun j : ℕ => {e : ℕ | e ∈ (stage ξ n j).LL}) ∧
        (∀ j : ℕ, lamId (shiftSeq ξ n) 0 ∉ (stage ξ n j).LL) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length) ∧ (∀ k : ℕ+, ∃ t : ℤ, betaL ξ n k = some t)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → urTimes ξ a (n - a).toNat ⊆ urTimes ξ a' (n - a').toNat) ∧ (∀ a : ℤ, a ≤ n → n ∉ urTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} = {t | ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ j j' : ℕ, j ≤ j' → lrTimes ξ n j ⊆ lrTimes ξ n j') ∧
        (∀ j : ℕ, (lrTimes ξ n j).Nonempty → n ∈ lrTimes ξ n j) ∧
        {t | ∃ j : ℕ, t ∈ lrTimes ξ n j} = {t | t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → ulTimes ξ a (n - a).toNat ⊆ ulTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → (ulTimes ξ a (n - a).toNat).Nonempty → n ∈ ulTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ ulTimes ξ a (n - a).toNat} = {t | t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t}) ∧
      ((∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
        ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t) ∧
      (∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e) ∧
      (∀ k : ℕ+, ∀ t : ℤ, betaL ξ n k = some t → ∀ᶠ a in atBot,
        ((stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind (planeEdgeTime ξ a (n - a).toNat) = some t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_2_13_boundaries W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
