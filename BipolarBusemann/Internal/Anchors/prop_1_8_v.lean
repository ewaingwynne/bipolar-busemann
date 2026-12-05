/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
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
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
import BipolarBusemann.Internal.Section4.RestS1Assembly
import BipolarBusemann.Internal.Section4.SideMirrorGeod

/-!
# Provider for `BipolarBusemann.prop_1_8_v`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_v.lean`.

Y is a.s. a measurable function of the left side of the quadrant geodesic from the source (via the mirror, `SideMirror`, and `slices_determined` at `W.dual`), and `X|ℕ` of the right side (`slices_determined`, `ae_increment_eq_slice`); the two sides are independent by the sealed `prop_3_7` (`prop_1_8_v_final`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory ProbabilityTheory BipolarBusemann

/-- prop_1_8_v, with exactly the statement of the anchor. -/
theorem prop_1_8_v (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ :=
  BipolarBusemann.Internal.Section4.prop_1_8_v_final W xdp X hX hBX Y hY hBY (BipolarBusemann.Internal.Section4.sideMirror W xdp true)

end BipolarBusemann.Internal
