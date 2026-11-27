/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Geodesic.IsBead
public import BipolarBusemann.Frozen.Infinite.firstBead
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.BeadLinkCut
public import BipolarBusemann.Internal.Quadrant.BeadStageLink

/-!
# Provider for `BipolarBusemann.lemma_3_14`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Lemma 3.14 is `lemma_3_14_of_links` (`Internal/Quadrant/BeadAssemble.lean`) applied to the two geometric links:
`beadStageLink` (`BeadStageLink.lean`: the first bead is the class of the stage map `m_{0,m}` at the first
`A ∩ B` time, via re-marking, class uniqueness and the face set, `BeadFace*.lean`, `BeadStage*.lean`) and
`beadNoEarlierCut` (`BeadLinkCut.lean`).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_3_14` (Lemma 3.14). -/
theorem lemma_3_14 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (n ℓ r : ℕ)
    (M : Rep n ℓ r) (hM : IsBead M.1) :
    μ {ζ | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^
          faceCount M.1 M.2.1.noMissing p.1 p.2 :=
  Quadrant.lemma_3_14_of_links Quadrant.beadStageLink Quadrant.beadNoEarlierCut W μ hμ n ℓ r M hM

end BipolarBusemann.Internal

end
