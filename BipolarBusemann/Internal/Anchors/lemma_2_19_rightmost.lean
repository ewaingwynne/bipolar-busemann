/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.leftPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.rightPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Internal.CutGlue.Lemma219Rightmost

/-!
# Provider for `BipolarBusemann.lemma_2_19_rightmost`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_19_rightmost.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The rightmost case is the leftmost case for the dual weights `W.dual` and the mirror bijection
`mirrorMLR : MLR ℓ r ≃ MLR r ℓ` (`BipolarBusemann.Internal.CutGlue.Lemma219Rightmost`): the mirror
exchanges the left and right sides of a path (`sideDarts_mirror`), hence leftmost and rightmost
geodesics, the left and right parts (`leftPartOfRightmost?_mirrorClass`,
`rightPartOfRightmost?_mirrorClass`), and `lawMLR_dual` identifies the laws.  The hypotheses `hℓ`,
`hr` and `hC` are not needed.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_2_19_rightmost` (Lemma 2.19, rightmost case). -/
theorem lemma_2_19_rightmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPartOfRightmost? xdp ω.2).isSome ∧ (rightPartOfRightmost? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A ∩
          (fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) :=
  BipolarBusemann.CutGlue.lemma219_rightmost W xdp ℓ r

end BipolarBusemann.Internal

end
