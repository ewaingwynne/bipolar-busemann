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
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Frozen.Quadrant.sliceH
import BipolarBusemann.Internal.Section4.RestS1Assembly
import BipolarBusemann.Internal.Section4.SideMirrorGeod
import BipolarBusemann.Internal.Section4.HTransportMain

/-!
# Provider for `BipolarBusemann.lemma_4_12`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_4_12.lean`.

`G` i.i.d. by the sealed `lemma_4_7`; `H_k` is a.s. the mirror of `G_{k+1}` of the coupled walk (`HTransport`), hence i.i.d. by `lemma_4_7` at `W.dual`; `G ⟂ H` because `G` is a function of the right side and `H` of the left side (`SideMirror`) of the quadrant geodesic, independent by `prop_3_7` (`lemma_4_12_final`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory ProbabilityTheory BipolarBusemann

/-- lemma_4_12, with exactly the statement of the anchor. -/
theorem lemma_4_12 (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧ (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ :=
  BipolarBusemann.Internal.Section4.lemma_4_12_final W xdp left (BipolarBusemann.Internal.Section4.hTransport W xdp left) (BipolarBusemann.Internal.Section4.sideMirror W xdp left)

end BipolarBusemann.Internal
