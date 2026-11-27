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
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Geodesic.IsBead
public import BipolarBusemann.Frozen.Infinite.firstBead
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
import BipolarBusemann.Internal.Anchors.lemma_3_14

/-!
# `lemma_3_14`
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Lemma 3.14 (`paper.txt:L1932-1938`): under `P̂_{(0,0)}`, the first bead `D` of the quadrant map has, for every finite bead `d`
(a class of `MAll` with a representative `M` that is a bead, `IsBead`, with `n` edges), the law
`P̂_{(0,0)}[D = d] = ν(1, -1)^{#E(d) - #F(d)} ∏_{F ∈ F(d)} ν(1 - r_F, ℓ_F - 1)`, where `F(d)` is the set of non-external faces of
`d`, `#F(d) = ∑_{a,b} f_{a,b}(d)` and a face of type `(a, b)` contributes `ν(1 - b, a - 1) = ν {face (b - 1) (a - 1)}`. -/
theorem lemma_3_14 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (n ℓ r : ℕ) (M : Rep n ℓ r)
    (hM : IsBead M.1) :
    μ {ζ | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^ faceCount M.1 M.2.1.noMissing p.1 p.2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarBusemann.Internal.lemma_3_14 W μ hμ n ℓ r M hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarBusemann

end

end
-- FROZEN_ANCHOR_SUFFIX_END
