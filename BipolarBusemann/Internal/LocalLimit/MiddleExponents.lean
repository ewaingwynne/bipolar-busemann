/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Exponent bookkeeping for the middle phase of Lemma A.1

The window `1/2 + 1/(2+η) < α < 1`, `1/(2+η) < γ < α - 1/2` of the truncation route
(`review/plans/local-limit-design.md` §1.3) and the elementary asymptotics used by the steps
(M1)-(M6):

* `MiddleWindow η α γ` and `exists_middleWindow` (a `γ` exists for every `α` of the paper's window,
  so the package is satisfiable);
* `MiddleWindow.one_lt_gamma_mul` (`γ(2+η) > 1`), `half_le_gamma_mul` (`γ(1+η) ≥ 1/2`),
  `delta_pos` (`2α - 1 - 2γ > 0`);
* `half_le_floor_nat`, `eventually_const_mul_rpow_neg_le`, `eventually_sq_mul_exp_le`.
-/

@[expose] public section

open Filter Topology

namespace BipolarBusemann.Internal.LocalLimit


/-- The window. -/
def MiddleWindow (η α γ : ℝ) : Prop :=
  0 < η ∧ 1 / 2 + 1 / (2 + η) < α ∧ α < 1 ∧ 1 / (2 + η) < γ ∧ γ < α - 1 / 2

theorem exists_middleWindow {η α : ℝ} (hη : 0 < η) (h1 : 1 / 2 + 1 / (2 + η) < α) (h2 : α < 1) :
    ∃ γ, MiddleWindow η α γ := by
  refine ⟨(1 / (2 + η) + (α - 1 / 2)) / 2, hη, h1, h2, ?_, ?_⟩ <;> linarith

namespace MiddleWindow
variable {η α γ : ℝ}

theorem eta_pos (h : MiddleWindow η α γ) : 0 < η := h.1
theorem inv_lt_gamma (h : MiddleWindow η α γ) : 1 / (2 + η) < γ := h.2.2.2.1
theorem gamma_pos (h : MiddleWindow η α γ) : 0 < γ := lt_trans (by have := h.1; positivity) h.inv_lt_gamma
theorem alpha_gt_half (h : MiddleWindow η α γ) : 1 / 2 < α := by
  have := h.2.1; have h0 : 0 < 1 / (2 + η) := by have := h.1; positivity
  linarith
theorem alpha_lt_one (h : MiddleWindow η α γ) : α < 1 := h.2.2.1
theorem alpha_pos (h : MiddleWindow η α γ) : 0 < α := lt_trans (by norm_num) h.alpha_gt_half
theorem one_lt_gamma_mul (h : MiddleWindow η α γ) : 1 < γ * (2 + η) := by
  have h2 : (0 : ℝ) < 2 + η := by have := h.1; linarith
  have := h.inv_lt_gamma
  rw [div_lt_iff₀ h2] at this
  linarith
theorem half_le_gamma_mul (h : MiddleWindow η α γ) : 1 / 2 ≤ γ * (1 + η) := by
  have h1 := h.one_lt_gamma_mul
  have := h.1
  have hγ := h.gamma_pos
  nlinarith
theorem delta_pos (h : MiddleWindow η α γ) : 0 < 2 * α - 1 - 2 * γ := by have := h.2.2.2.2; linarith
theorem gamma_lt_alpha (h : MiddleWindow η α γ) : γ < α := by have := h.2.2.2.2; linarith
end MiddleWindow

theorem half_le_floor_nat {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  linarith

theorem one_le_natCast_rpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ (n : ℝ) ^ a :=
  Real.one_le_rpow (by exact_mod_cast hn) ha

theorem eventually_const_mul_rpow_neg_le {b : ℝ} (hb : 0 < b) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-b) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  have h2 := h.const_mul C
  rw [mul_zero] at h2
  exact h2.eventually (ge_mem_nhds hε)

theorem eventually_sq_mul_exp_le {δ c ε : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ) ^ δ)) ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / δ) c hc).comp h1
  refine (h2.eventually (ge_mem_nhds hε)).mono fun n hn => ?_
  simp only [Function.comp] at hn
  have : ((n : ℝ) ^ δ) ^ (2 / δ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hδ.ne']
    norm_num
  rw [this] at hn
  simpa [neg_mul] using hn

end BipolarBusemann.Internal.LocalLimit

end
