/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Infinite.CutVertex
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
import BipolarBusemann.Internal.Quadrant.Assembly

/-!
# Provider for `BipolarBusemann.prop_3_3`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_3_3.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proposition 3.3 (`paper.txt:L1559-1562`): almost surely the quadrant map has infinitely many cut
vertices.  The proof is in `BipolarBusemann.Internal.Quadrant.*`: the forward half of Lemma 3.8
(`Quadrant/Forward.lean`) and the a.s. infinitude of the cut times `A_n ∩ B_n`
(`Quadrant/Assembly.lean`).
-/

public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.prop_3_3` (Proposition 3.3). -/
theorem prop_3_3 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite :=
  Quadrant.prop_3_3 W μ hμ

end BipolarBusemann.Internal

end
