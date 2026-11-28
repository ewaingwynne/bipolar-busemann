/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.leftPathPlane
import BipolarBusemann.Internal.Boundary.LeftMerge

/-!
# Provider for `BipolarBusemann.lemma_2_15_left`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_15_left.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Reflection: the sealed right case for `W.dual` is transported through the coupling `Ψ` and the
mirror isomorphism (`Internal/Boundary/LeftMerge.lean`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Lemma 2.15, leftmost case, with exactly the statement of the anchor. -/
theorem lemma_2_15_left (W : BipolarBusemann.Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (BipolarBusemann.leftPathPlane ξ n p).isSome) ∧
        (∀ n : ℕ, (BipolarBusemann.leftPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ,
        BipolarBusemann.leftPathPlane ξ (s + n) p = BipolarBusemann.leftPathPlane ξ (t + n) q :=
  lemma_2_15_left_core W

end BipolarBusemann.Internal
