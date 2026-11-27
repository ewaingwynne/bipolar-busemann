/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Internal.Walk.QuadrantLaw

/-!
# Provider for `BipolarBusemann.exists_unique_quadrantLaw`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is the instantiation of the generic conditioned-walk theory: the quadrant law is the law
`Phat W.nu Lstep x` of the walk conditioned to stay nonnegative (`BipolarBusemann.Internal.Walk`).
-/

public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.exists_unique_quadrantLaw` (Definition 3.1 / (3.3)-(3.4)). -/
theorem exists_unique_quadrantLaw (W : Weights) (x : ℕ) :
    ∃! μ : Measure (ℕ → Step), IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ :=
  Walk.existsUnique_isQuadrantLaw W x

end BipolarBusemann.Internal

end
