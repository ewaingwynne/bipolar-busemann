module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.Consume
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# Lemma 2.13, boundaries: the conjuncts proved by packets IN1 and IN2, bundled

`lemma_2_13_boundaries_partial` states, almost surely and for every `n`, the conjuncts (B1), (B2),
(B3), (U1), (U2), (R1), (R2), (L1), (L2), (E1), (E2) of `lemma_2_13_boundaries`, with exactly the
frozen text of each conjunct.  The remaining conjuncts (B4), (U3), (R3), (L3), (E3), which identify
the boundaries with the `β` sequences, are packets IN3 and IN4.
-/

@[expose] public section

open MeasureTheory Filter
open BipolarBusemann.Internal.LocalLimit.Exhaust

namespace BipolarBusemann

/-- (B3) almost surely, for all `n`. -/
theorem bdy_B3_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length := by
  filter_upwards [ae_oscZ W] with ξ hO n using bdy_B3 ξ hO n

/-- (E1) almost surely, for all `n`. -/
theorem bdy_E1_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
      ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t := by
  filter_upwards [ae_oscZ W] with ξ hO n using bdy_E1 ξ hO n

/-- (E2) almost surely, for all `n`. -/
theorem bdy_E2_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∀ k : ℕ+, ∀ᶠ j in atTop,
      ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e := by
  filter_upwards [ae_oscZ W] with ξ hO n using bdy_E2 ξ hO n

/-- The conjuncts (B1), (B2), (B3), (U1), (U2), (R1), (R2), (L1), (L2), (E1), (E2) of
`lemma_2_13_boundaries`, in the layout of the frozen statement. -/
theorem lemma_2_13_boundaries_partial (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (Monotone (fun j : ℕ => {e : ℕ | e ∈ (stage ξ n j).LL}) ∧
        (∀ j : ℕ, lamId (shiftSeq ξ n) 0 ∉ (stage ξ n j).LL) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → urTimes ξ a (n - a).toNat ⊆ urTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → n ∉ urTimes ξ a (n - a).toNat)) ∧
      ((∀ j j' : ℕ, j ≤ j' → lrTimes ξ n j ⊆ lrTimes ξ n j') ∧
        (∀ j : ℕ, (lrTimes ξ n j).Nonempty → n ∈ lrTimes ξ n j)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → ulTimes ξ a (n - a).toNat ⊆ ulTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → (ulTimes ξ a (n - a).toNat).Nonempty → n ∈ ulTimes ξ a (n - a).toNat)) ∧
      ((∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
        ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t) ∧
      (∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e)) := by
  filter_upwards [ae_oscZ W] with ξ hO n
  exact ⟨⟨bdy_B1 ξ n, bdy_B2 ξ n, bdy_B3 ξ hO n⟩, ⟨bdy_U1 ξ n, bdy_U2 ξ n⟩,
    ⟨bdy_R1 ξ n, bdy_R2 ξ n⟩, ⟨bdy_L1 ξ n, bdy_L2 ξ n⟩, ⟨bdy_E1 ξ hO n, bdy_E2 ξ hO n⟩⟩

end BipolarBusemann

end
