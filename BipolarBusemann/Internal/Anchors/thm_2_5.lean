/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.IsConeWalk
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Internal.KMSW.Thm25Main

/-!
# Provider for `BipolarBusemann.thm_2_5`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/thm_2_5.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Theorem 2.5 (the KMSW bijection) is assembled in `BipolarBusemann.Internal.KMSW.Thm25Main`: existence and
uniqueness of the class of a cone walk (face-shape lemma and composition of `KIso`s), injectivity by peeling the
last step (`peel_kmapQ_step`, `peel_iso`), and surjectivity from `surj_Q1` read back through Lemma 2.7.
-/

public section

namespace BipolarBusemann.Internal

/-- Provider of `BipolarBusemann.thm_2_5` (Theorem 2.5, the KMSW bijection). -/
theorem thm_2_5 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) :=
  Thm25.thm25_main hℓ hr

end BipolarBusemann.Internal

end
