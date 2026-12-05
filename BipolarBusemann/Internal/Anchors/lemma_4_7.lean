/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Internal.Section4.Lemma47Prov

/-!
# Provider for `BipolarBusemann.lemma_4_7`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_4_7.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is `BipolarBusemann.Internal.Section4.lemma_4_7_main`: all slices are defined almost surely
(`ae_sliceG_isSome`); the slices on the two sides of `P_m` are measurable functions of the two sides of `P_m`
(`slices_determined`), which are independent and stationary on each side (`lemma45`, Lemma 4.5); independence of
the family follows from independence across every cut (`iIndepFun_of_indepFun_int_cuts`).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_4_7` (Lemma 4.7). -/
theorem lemma_4_7 (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1)
      W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0)
      W.lawZ W.lawZ) :=
  Section4.lemma_4_7_main W xdp left

end BipolarBusemann.Internal

end
