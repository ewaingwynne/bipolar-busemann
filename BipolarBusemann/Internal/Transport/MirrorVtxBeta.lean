module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorVtx
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Internal.Infinite.GlueMono

/-!
# Selectors are functions of the vertex; the `beta` relation (packet LL-T4d2, part 3)

* `planeLim_glue`: `planeLim f ξ j σ` depends only on the vertex class `[(j, σ)]`;
* `leftPathPlane_glue`, `rightPathPlane_glue`: so do the forward paths;
* `MirrorPlaneIso.betaR_betaV`, `betaV_betaR`: the true form of the design's `beta` relation (see AUTO-28),
  for any `m` whose edge starts (respectively ends) at the image vertex.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Filter

theorem evLimBot_congr {α : Type*} {g g' : ℤ → Option α} (h : ∀ᶠ a in atBot, g a = g' a) :
    evLimBot g = evLimBot g' := by
  classical
  by_cases hc : ∃ x, ∀ᶠ a in atBot, g a = some x
  · obtain ⟨x, hx⟩ := hc
    rw [evLimBot_of_eventually g (some x) hx,
      evLimBot_of_eventually g' (some x) (by filter_upwards [h, hx] with a h1 h2; rw [← h1, h2])]
  · have hc' : ¬ ∃ x, ∀ᶠ a in atBot, g' a = some x := by
      rintro ⟨x, hx⟩
      exact hc ⟨x, by filter_upwards [h, hx] with a h1 h2; rw [h1, h2]⟩
    simp only [evLimBot, dif_neg hc, dif_neg hc']

/-- **A plane selector is a function of the vertex.** -/
theorem planeLim_glue (f : KState → ℕ → Option ℕ) (ξ : ℤ → Step) {p q : ℤ × Bool}
    (h : Glue ξ p q) : planeLim f ξ p.1 p.2 = planeLim f ξ q.1 q.2 := by
  obtain ⟨a₀, ha₀, he⟩ := h
  unfold planeLim
  apply evLimBot_congr
  filter_upwards [eventually_le_atBot a₀] with a ha
  have hp : a ≤ p.1 := le_trans ha (le_trans ha₀ (min_le_left _ _))
  have hq : a ≤ q.1 := le_trans ha (le_trans ha₀ (min_le_right _ _))
  have e := glue_mono ξ a₀ a ha p.1 q.1 (le_trans ha₀ (min_le_left _ _))
    (le_trans ha₀ (min_le_right _ _)) p.2 q.2 he
  simp only [hp, hq, if_true, e]

theorem leftOutPlane_glue (ξ : ℤ → Step) {p q : ℤ × Bool} (h : Glue ξ p q) :
    leftOutPlane ξ p.1 p.2 = leftOutPlane ξ q.1 q.2 := planeLim_glue _ ξ h

theorem rightOutPlane_glue (ξ : ℤ → Step) {p q : ℤ × Bool} (h : Glue ξ p q) :
    rightOutPlane ξ p.1 p.2 = rightOutPlane ξ q.1 q.2 := planeLim_glue _ ξ h

theorem leftPathPlane_glue (ξ : ℤ → Step) (n : ℕ) {p q : ℤ × Bool} (h : Glue ξ p q) :
    leftPathPlane ξ n p = leftPathPlane ξ n q := by
  cases n with
  | zero => exact leftOutPlane_glue ξ h
  | succ n => simp only [leftPathPlane, leftOutPlane_glue ξ h]

theorem rightPathPlane_glue (ξ : ℤ → Step) (n : ℕ) {p q : ℤ × Bool} (h : Glue ξ p q) :
    rightPathPlane ξ n p = rightPathPlane ξ n q := by
  cases n with
  | zero => exact rightOutPlane_glue ξ h
  | succ n => simp only [rightPathPlane, rightOutPlane_glue ξ h]

namespace MirrorPlaneIso

variable {ξ η : ℤ → Step} (I : MirrorPlaneIso ξ η)

/-- `β_n^R` is sent to `β_m` for any edge `λ_m` of `η` starting at the head of the image edge
(`λ_m^-` is the vertex `λ_{tm n}^+`). -/
theorem betaR_betaV (n : ℤ) {m : ℤ} (hm : Glue η (m, false) (I.tm n, true)) (k : ℕ+) :
    (betaR ξ n k).map I.tm = betaV η m k := by
  rw [I.betaR_leftPath n k]
  exact (leftPathPlane_glue η _ hm).symm

/-- `β_n` is sent to `β_m^R` for any edge `λ_m` of `η` ending at the tail of the image edge
(`λ_m^+` is the vertex `λ_{tm n}^-`). -/
theorem betaV_betaR (n : ℤ) {m : ℤ} (hm : Glue η (m, true) (I.tm n, false)) (k : ℕ+) :
    (betaV ξ n k).map I.tm = betaR η m k := by
  rw [I.betaV_rightPath n k]
  exact (rightPathPlane_glue η _ hm).symm

end MirrorPlaneIso

end BipolarBusemann

end
