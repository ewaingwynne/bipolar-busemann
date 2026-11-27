module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.StageSel

/-!
# The double limits `leftOutPlane`, `rightOutPlane` are eventually constant on the interiority event
(packet LL-B1, deliverable 5)

Interiority of the vertex is an explicit hypothesis here (`planeLim_eq_of_interior`); deriving it from the
oscillation of the walk is the separate packet LL-B3.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

theorem evLim_of_eventually {α : Type*} (g : ℕ → Option α) (c : Option α)
    (h : ∀ᶠ k in atTop, g k = c) : evLim g = c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ k in atTop, g k = some x
  · have h1 : evLim g = some hc.choose := by simp only [evLim, dif_pos hc]
    rw [h1]
    obtain ⟨k, hk1, hk2⟩ := (hc.choose_spec.and h).exists
    rw [← hk2, hk1]
  · have h1 : evLim g = none := by simp only [evLim, dif_neg hc]
    rw [h1]
    cases c with
    | none => rfl
    | some x => exact absurd ⟨x, h⟩ hc

theorem evLimBot_of_eventually {α : Type*} (g : ℤ → Option α) (c : Option α)
    (h : ∀ᶠ a in atBot, g a = c) : evLimBot g = c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ a in atBot, g a = some x
  · have h1 : evLimBot g = some hc.choose := by simp only [evLimBot, dif_pos hc]
    rw [h1]
    obtain ⟨k, hk1, hk2⟩ := (hc.choose_spec.and h).exists
    rw [← hk2, hk1]
  · have h1 : evLimBot g = none := by simp only [evLimBot, dif_neg hc]
    rw [h1]
    cases c with
    | none => rfl
    | some x => exact absurd ⟨x, h⟩ hc

/-- On the interiority event the half-plane limit `k → ∞` exists at every earlier start and equals the
value at the start `a₀`, stage `k₀`. -/
theorem evLim_selTime_of_interior (f : KState → ℕ → Option ℕ) (hf : SelFn f) (ξ : ℤ → Step) (j : ℤ)
    (σ : Bool) {a₀ a : ℤ} {k₀ : ℕ} (ha : a ≤ a₀) (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    evLim (fun k => selTime f ξ a k j σ) = selTime f ξ a₀ k₀ j σ := by
  apply evLim_of_eventually
  rw [Filter.eventually_atTop]
  exact ⟨k₀ + (a₀ - a).toNat, fun k' hk' =>
    selTime_embed f hf ξ ha j ha₀ σ hk₀ hint hk'⟩

/-- **Deliverable 5.**  On the event that the endpoint `(j, σ)` is off the outer cycle of the stage
`m_{a₀, a₀+k₀}`, the double limit defining `leftOutPlane`/`rightOutPlane` (`k → ∞` first, then `a → -∞`)
is eventually constant in `a`, and equals the time selected in that stage. -/
theorem planeLim_eq_of_interior (f : KState → ℕ → Option ℕ) (hf : SelFn f) (ξ : ℤ → Step) (j : ℤ)
    (σ : Bool) {a₀ : ℤ} {k₀ : ℕ} (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    planeLim f ξ j σ = selTime f ξ a₀ k₀ j σ := by
  rw [planeLim_eq_evLimBot]
  apply evLimBot_of_eventually
  rw [Filter.eventually_atBot]
  refine ⟨a₀, fun a ha => ?_⟩
  rw [if_pos (ha.trans ha₀)]
  exact evLim_selTime_of_interior f hf ξ j σ ha ha₀ hk₀ hint

theorem leftOutPlane_eq_of_interior (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}
    (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    leftOutPlane ξ j σ = selTime KState.leftOut ξ a₀ k₀ j σ :=
  planeLim_eq_of_interior KState.leftOut (Or.inl rfl) ξ j σ ha₀ hk₀ hint

theorem rightOutPlane_eq_of_interior (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}
    (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    rightOutPlane ξ j σ = selTime KState.rightOut ξ a₀ k₀ j σ :=
  planeLim_eq_of_interior KState.rightOut (Or.inr rfl) ξ j σ ha₀ hk₀ hint

end BipolarBusemann

end
