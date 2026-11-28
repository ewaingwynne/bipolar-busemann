/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Internal.Quadrant.Prop37Lambda2

/-!
# Provider for `BipolarBusemann.prop_3_7`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_3_7.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is `BipolarBusemann.Internal.Quadrant.prop_3_7_main`: the finite sides `M^L_s`, `M^R_s` are
independent (packet G6), and the infinite sides `qSideMap` are, almost surely, the measurable limit
`lamLim (gRead side)` of the ball readings of the finite sides (packet G6b).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.prop_3_7` (Proposition 3.7). -/
theorem prop_3_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind)
    (left : Bool) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0)
      (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ :=
  Quadrant.prop_3_7_main W μ hμ xdp left

end BipolarBusemann.Internal

end
