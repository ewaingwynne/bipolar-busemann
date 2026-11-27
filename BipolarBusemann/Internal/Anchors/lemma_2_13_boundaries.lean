/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime
public import BipolarBusemann.Frozen.Infinite.ulTimes
public import BipolarBusemann.Frozen.Infinite.urTimes
public import BipolarBusemann.Frozen.Infinite.lrTimes
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.shiftSeq
import BipolarBusemann.Internal.Boundary.ConsumePartial
import BipolarBusemann.Internal.Boundary.BetaR3
import BipolarBusemann.Internal.Boundary.BetaLFinal

/-!
# Provider for `BipolarBusemann.lemma_2_13_boundaries`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/lemma_2_13_boundaries.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The eleven conjuncts (B1)-(B3), (U1), (U2), (R1), (R2), (L1), (L2), (E1), (E2) come from
`lemma_2_13_boundaries_partial` (packets IN1, IN2); (U3), (R3) from KR (`bdy_U3`, `bdy_R3`);
(B4), (E3), (L3) from KL (`bdy_B4`, `bdy_E3`, `bdy_L3`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Lemma 2.13, first part, with exactly the statement of the anchor. -/
theorem lemma_2_13_boundaries (W : BipolarBusemann.Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (Monotone (fun j : ℕ => {e : ℕ | e ∈ (BipolarBusemann.stage ξ n j).LL}) ∧
        (∀ j : ℕ, BipolarBusemann.lamId (BipolarBusemann.shiftSeq ξ n) 0 ∉
          (BipolarBusemann.stage ξ n j).LL) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (BipolarBusemann.stage ξ n j).LL.length) ∧
        (∀ k : ℕ+, ∃ t : ℤ, BipolarBusemann.betaL ξ n k = some t)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n →
          BipolarBusemann.urTimes ξ a (n - a).toNat ⊆ BipolarBusemann.urTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → n ∉ BipolarBusemann.urTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ BipolarBusemann.urTimes ξ a (n - a).toNat} =
          {t | ∃ k : ℕ+, BipolarBusemann.betaR ξ n k = some t}) ∧
      ((∀ j j' : ℕ, j ≤ j' → BipolarBusemann.lrTimes ξ n j ⊆ BipolarBusemann.lrTimes ξ n j') ∧
        (∀ j : ℕ, (BipolarBusemann.lrTimes ξ n j).Nonempty → n ∈ BipolarBusemann.lrTimes ξ n j) ∧
        {t | ∃ j : ℕ, t ∈ BipolarBusemann.lrTimes ξ n j} =
          {t | t = n ∨ ∃ k : ℕ+, BipolarBusemann.betaR ξ n k = some t}) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n →
          BipolarBusemann.ulTimes ξ a (n - a).toNat ⊆ BipolarBusemann.ulTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → (BipolarBusemann.ulTimes ξ a (n - a).toNat).Nonempty →
          n ∈ BipolarBusemann.ulTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ BipolarBusemann.ulTimes ξ a (n - a).toNat} =
          {t | t = n ∨ ∃ k : ℕ+, BipolarBusemann.betaL ξ n k = some t}) ∧
      ((∀ a : ℤ, a ≤ n → ∀ e ∈ (BipolarBusemann.stage ξ a (n - a).toNat).UR,
        ∃ t, BipolarBusemann.evLim (fun k => BipolarBusemann.planeEdgeTime ξ a k e) = some t) ∧
      (∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e,
        (BipolarBusemann.stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e) ∧
      (∀ k : ℕ+, ∀ t : ℤ, BipolarBusemann.betaL ξ n k = some t → ∀ᶠ a in atBot,
        ((BipolarBusemann.stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind
          (BipolarBusemann.planeEdgeTime ξ a (n - a).toNat) = some t)) := by
  filter_upwards [BipolarBusemann.lemma_2_13_boundaries_partial W, ae_oscZ W] with ξ hP hO n
  obtain ⟨⟨hB1, hB2, hB3⟩, ⟨hU1, hU2⟩, ⟨hR1, hR2⟩, ⟨hL1, hL2⟩, ⟨hE1, hE2⟩⟩ := hP n
  exact ⟨⟨hB1, hB2, hB3, BipolarBusemann.bdy_B4 ξ hO n⟩,
    ⟨hU1, hU2, BipolarBusemann.bdy_U3 ξ hO n⟩, ⟨hR1, hR2, BipolarBusemann.bdy_R3 ξ hO n⟩,
    ⟨hL1, hL2, BipolarBusemann.bdy_L3 ξ hO n⟩, ⟨hE1, hE2, BipolarBusemann.bdy_E3 ξ hO n⟩⟩

end BipolarBusemann.Internal

end
