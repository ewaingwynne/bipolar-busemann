module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorPlane
public import BipolarBusemann.Frozen.Anchors.lemma_2_15_right

/-!
# Lemma 2.15, leftmost case, by reflection

Almost surely `ξ` and `Ψ ξ` are related by a `MirrorSel`, which exchanges leftmost paths of `ξ` with
rightmost paths of `Ψ ξ`; the sealed right case for `W.dual` is transported through `coup_law`.
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Lemma 2.15, leftmost case, with exactly the statement of the anchor. -/
theorem lemma_2_15_left_core (W : BipolarBusemann.Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (BipolarBusemann.leftPathPlane ξ n p).isSome) ∧
        (∀ n : ℕ, (BipolarBusemann.leftPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ,
        BipolarBusemann.leftPathPlane ξ (s + n) p = BipolarBusemann.leftPathPlane ξ (t + n) q := by
  have hR := BipolarBusemann.lemma_2_15_right W.dual
  have hmap : ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (BipolarBusemann.rightPathPlane (Transport.Psi ξ) n p).isSome) ∧
        (∀ n : ℕ, (BipolarBusemann.rightPathPlane (Transport.Psi ξ) n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, BipolarBusemann.rightPathPlane (Transport.Psi ξ) (s + n) p =
        BipolarBusemann.rightPathPlane (Transport.Psi ξ) (t + n) q := by
    rw [← Transport.coup_law W] at hR
    exact ae_of_ae_map (Transport.aemeasurable_Psi W) hR
  filter_upwards [hmap, BipolarBusemann.ae_mirrorSel W] with ξ h ⟨I⟩ p q
  have key : ∀ (n : ℕ) (r : ℤ × Bool),
      BipolarBusemann.rightPathPlane (Transport.Psi ξ) n (I.tm r.1, r.2) =
        (BipolarBusemann.leftPathPlane ξ n r).map I.tm := fun n r => (I.leftPath n r).symm
  obtain ⟨-, -, s, t, hst⟩ := h (I.tm p.1, p.2) (I.tm q.1, q.2)
  refine ⟨fun n => ?_, fun n => ?_, s, t, fun n => ?_⟩
  · have := (h (I.tm p.1, p.2) (I.tm q.1, q.2)).1 n
    rw [key n p] at this
    simpa using this
  · have := (h (I.tm p.1, p.2) (I.tm q.1, q.2)).2.1 n
    rw [key n q] at this
    simpa using this
  · have := hst n
    rw [key, key] at this
    exact Option.map_injective I.tm.injective this

end BipolarBusemann.Internal
