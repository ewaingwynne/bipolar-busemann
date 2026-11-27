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
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Internal.CutGlue.Lemma219Leftmost

/-!
# Provider for `BipolarBusemann.lemma_2_19_leftmost`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_19_leftmost.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Lemma 2.19 (leftmost case) is assembled in `BipolarBusemann.Internal.CutGlue`: the class-level gluing
bijection `PhiMap` (CG10, `PhiDef`) with the face-count and weight identities (`WeightGlue`,
`WeightRep`), the key lemma `W(S_h) W(S_h ∩ A' ∩ B') = W(S_h ∩ A') W(S_h ∩ B')` (`Lemma219Key`) and
the conditional independence (`Lemma219Leftmost`).  The hypotheses `hℓ`, `hr` and `hC` are not needed.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_2_19_leftmost` (Lemma 2.19, leftmost case). -/
theorem lemma_2_19_leftmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPart? xdp ω.2).isSome ∧ (rightPart? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A ∩ (fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) :=
  BipolarBusemann.CutGlue.lemma219_leftmost W xdp ℓ r

end BipolarBusemann.Internal

end
