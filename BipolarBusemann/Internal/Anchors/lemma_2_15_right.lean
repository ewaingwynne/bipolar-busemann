/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.rightPathPlane
import BipolarBusemann.Internal.Boundary.Merge
import BipolarBusemann.Internal.LocalLimit.ExhaustMain
import BipolarBusemann.Internal.LocalLimit.ExhaustOsc

/-!
# Provider for `BipolarBusemann.lemma_2_15_right`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_15_right.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is deterministic on `OscZ ξ ∩ VertexExh ξ` (both almost sure): existence of the rightmost
out edge (`RightOut`), reduction to heads `(t₀, true)`, finiteness of the symmetric difference of
the time sets of the paths from two heads and merging (`Merge`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Lemma 2.15, rightmost case, with exactly the statement of the anchor. -/
theorem lemma_2_15_right (W : BipolarBusemann.Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (BipolarBusemann.rightPathPlane ξ n p).isSome) ∧
        (∀ n : ℕ, (BipolarBusemann.rightPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ,
        BipolarBusemann.rightPathPlane ξ (s + n) p = BipolarBusemann.rightPathPlane ξ (t + n) q := by
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_vertexExh W,
    BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hV hO p q
  refine ⟨fun n => BipolarBusemann.rightPathPlane_isSome hO hV n p,
    fun n => BipolarBusemann.rightPathPlane_isSome hO hV n q, ?_⟩
  obtain ⟨c, t₀, hc⟩ := BipolarBusemann.rightPathPlane_reduce hO hV p
  obtain ⟨d, u₀, hd⟩ := BipolarBusemann.rightPathPlane_reduce hO hV q
  obtain ⟨s, t, hst⟩ := BipolarBusemann.rightPathPlane_merge_true hO t₀ u₀
  refine ⟨c + s, d + t, fun n => ?_⟩
  rw [Nat.add_assoc, Nat.add_assoc, hc, hd, hst]

end BipolarBusemann.Internal

end
