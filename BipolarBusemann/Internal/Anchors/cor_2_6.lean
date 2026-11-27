/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Maps.Weights_lawMn
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Internal.KMSW.Cor26Main

/-!
# Provider for `BipolarBusemann.cor_2_6`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/cor_2_6.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Corollary 2.6 is assembled in `BipolarBusemann.Internal.KMSW.Cor26*` from the sealed bijection of Theorem 2.5:
the face census I10 (`Cor26Faces`, `Cor26Census`), the product formula `∏ ν{w_j} = c^{n-1} · weight`
(`Cor26Weight`), finiteness of `ConeWalk` and the cylinder decomposition of the cone event (`Cor26Cyl`), and
the conditional law (`Cor26Main`).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.cor_2_6` (Corollary 2.6). -/
theorem cor_2_6 (W : Weights) (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : 0 < W.lawZ (coneEvent n ℓ r)) :
    (∀ c : Mnlr n ℓ r,
      ProbabilityTheory.cond W.lawZ (coneEvent n ℓ r) {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
        W.lawMn n ℓ r {c}) ∧
    0 < W.massMn n ℓ r ∧ W.massMn n ℓ r = W.lawZ (coneEvent n ℓ r) / W.c ^ (n - 1) :=
  Cor26.cor26_main W hn hℓ hr hP

end BipolarBusemann.Internal

end
