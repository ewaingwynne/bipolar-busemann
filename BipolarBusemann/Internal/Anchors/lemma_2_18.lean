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
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.tauR
public import BipolarBusemann.Frozen.KMSW.eventR
public import BipolarBusemann.Internal.KMSW.Lemma218Final

/-!
# Provider for `BipolarBusemann.lemma_2_18`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_18.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Lemma 2.18 is assembled in `BipolarBusemann.Internal.KMSW.Lemma218*` from the sealed Theorem 2.5 and the
cylinder calculus of `Cor26Cyl`: on `E(r) ∩ {τ_r = k}` the first `k - 1` steps form a cone walk of some
`ConeWalk k ℓ r` followed by an east step (`Lemma218Event`), so `E(r) ∩ {M(r) = c}` is one cylinder of
probability `c^n · weight c` (`Lemma218Main`); `τ_r < ∞` almost surely by recurrence of the skip-free
walk `-R` (`Lemma218Hit`); `0 < P[E(r)] < 1` by an explicit cylinder inside and one outside (`Lemma218Final`).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.lemma_2_18` (Lemma 2.18). -/
theorem lemma_2_18 (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    (0 < W.lawZ (eventR r) ∧ W.lawZ (eventR r) < 1) ∧
    (∀ (ℓ n : ℕ) (c : Mnlr n ℓ r),
      ProbabilityTheory.cond W.lawZ (eventR r)
        {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} =
        W.c ^ n * (weight W.ω c : ℝ≥0∞) / W.lawZ (eventR r)) ∧
    ProbabilityTheory.cond W.lawZ (eventR r)
      {ξ | ¬ ∃ (ℓ n : ℕ) (c : Mnlr n ℓ r) (k : ℕ), tauR r ξ = (k : ℕ∞) ∧
        KReps (runSteps (walkPrefix ξ (k - 1))) c} = 0 :=
  Lemma218.lemma218_main W r hr

end BipolarBusemann.Internal

end
