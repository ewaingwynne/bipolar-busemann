/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.AssemblyBlocks
public import BipolarBusemann.Internal.LocalLimit.MiddlePhase

/-!
# Lemma A.1, (A.5), assembled for every `n = m + k d`

For `P : PathNums` supported by `W` and `α` in the window (`MiddleWindow W.η α γ`) there are
`c₁, c₂ > 0` with
`ofReal (c₁ exp (-(c₂ n ^ α))) ≤ W.lawN (pathEvent (1, r) n (ℓ, 1))` for all `n = m + k d`, `k ≥ 0`
(`lemmaA1_A5`).  Large `n` (`n ≥ n₂`) combine `blocks_prob` (LL-A2 phases and LL-A3 middle phase);
the finitely many small `n` use (A.4) (`list4_prob`).  The constants do not depend on `k`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

namespace PathNums

variable (P : PathNums)

/-- `q₀` as the image of a real number in `(0, 1]`. -/
theorem q0_real (W : Weights) (hP : P.Supported W) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ P.q0 W = ENNReal.ofReal r := by
  have hne := P.q0_ne_top W
  have hle : P.q0 W ≤ 1 := by
    refine (P.q0_le_east W).trans ?_
    rw [← Internal.Walk.nu_singleton]; exact prob_le_one
  refine ⟨(P.q0 W).toReal, ENNReal.toReal_pos (P.q0_pos hP).ne' hne, ?_,
    (ENNReal.ofReal_toReal hne).symm⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Large `n`: the exponential lower bound from the three blocks. -/
theorem A5_large (W : Weights) (hP : P.Supported W) {α γ : ℝ} (hw : MiddleWindow W.η α γ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hqr : P.q0 W = ENNReal.ofReal r) :
    ∃ (c₁ c₂ : ℝ) (n₂ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ n k : ℕ, n = P.m + k * P.d → n₂ ≤ n →
      ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n : ℝ) ^ α))) ≤
        W.lawN (pathEvent P.start n P.target) := by
  obtain ⟨C'', n₂, hC0, hmid⟩ := middle_phase_exp W P hP hw
  set L : ℝ := -Real.log r with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonpos hr0.le hr1; rw [hL]; linarith
  have hα := hw.alpha_pos
  have hK := K1_pos W
  set X : ℝ := 40 * K1 W ^ 2 with hX
  have hX0 : 0 < X := by positivity
  set A : ℝ := X ^ α / α with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Real.exp (-(L * P.m)), L * P.d + C'' + A + 1, max n₂ 1, Real.exp_pos _, by positivity,
    fun n k hnk hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hqk, hmidn⟩ := hmid n k hnk hn2
  set q := qOf α n with hq
  set i := (k - q) * P.d with hi
  have hlen : n = P.m + q * P.d + i := by
    rw [hi, hnk, add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hqk]
  have hblocks := P.blocks_prob W q i
  rw [← hlen] at hblocks
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set Y : ℝ := (n : ℝ) ^ α with hY
  have hqY : (q : ℝ) ≤ Y := qOf_le hα.le n
  have hsq : Real.sqrt n ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR hw.alpha_gt_half.le
  have hlogn : Real.log (X * n) ≤ A * Y := by
    have := Real.log_le_rpow_div (x := X * n) (by positivity) hα
    rw [Real.mul_rpow hX0.le hn0.le, ← hY] at this
    calc _ ≤ _ := this
      _ = A * Y := by rw [hA]; ring
  have hpow : P.q0 W ^ (P.m + q * P.d) = ENNReal.ofReal (Real.exp (-(L * (P.m + q * P.d)))) := by
    rw [hqr, ← ENNReal.ofReal_pow hr0.le]
    congr 1
    have : r ^ (P.m + q * P.d) = Real.exp (((P.m + q * P.d : ℕ) : ℝ) * Real.log r) := by
      rw [Real.exp_nat_mul, Real.exp_log hr0]
    rw [this, hL]
    congr 1; push_cast; ring
  refine le_trans ?_ hblocks
  refine le_trans ?_ (mul_le_mul' hpow.ge hmidn)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(L * ((P.m : ℝ) + q * P.d))) *
      (Real.exp (-(C'' * Real.sqrt n)) / (40 * (K1 W ^ 2 * n))) =
      Real.exp (-(L * ((P.m : ℝ) + q * P.d)) - C'' * Real.sqrt n - Real.log (X * n)) := by
    have h40 : (40 * (K1 W ^ 2 * (n : ℝ))) = X * n := by rw [hX]; ring
    rw [h40]
    simp only [sub_eq_add_neg, Real.exp_add]
    rw [Real.exp_neg (Real.log (X * n)), Real.exp_log (by positivity)]
    ring
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : L * (q * P.d) ≤ L * (Y * P.d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqY (Nat.cast_nonneg _)) hL0
  have h2 : C'' * Real.sqrt n ≤ C'' * Y := mul_le_mul_of_nonneg_left hsq hC0
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hn0.le _
  nlinarith

end PathNums

/-- **Lemma A.1, (A.5), all `k ≥ 0`.** -/
theorem lemmaA1_A5 (W : Weights) (P : PathNums) (hP : P.Supported W) {α γ : ℝ}
    (hw : MiddleWindow W.η α γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ,
      ENNReal.ofReal (c₁ * Real.exp (-(c₂ * ((P.m + k * P.d : ℕ) : ℝ) ^ α))) ≤
        W.lawN (pathEvent P.start (P.m + k * P.d) P.target) := by
  obtain ⟨r, hr0, hr1, hqr⟩ := P.q0_real W hP
  obtain ⟨c₁', c₂, n₂, hc₁, hc₂, hlarge⟩ := P.A5_large W hP hw hr0 hr1 hqr
  set L : ℝ := -Real.log r with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonpos hr0.le hr1; rw [hL]; linarith
  refine ⟨min c₁' (Real.exp (-(L * n₂))), c₂, lt_min hc₁ (Real.exp_pos _), hc₂, fun k => ?_⟩
  by_cases hk : n₂ ≤ P.m + k * P.d
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlarge _ k rfl hk)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
  · have hlt : P.m + k * P.d ≤ n₂ := by omega
    have hl4 := P.list4_prob (W := W) k
    rw [hqr, ← ENNReal.ofReal_pow hr0.le] at hl4
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hl4
    have hpw : r ^ (P.m + k * P.d) = Real.exp (-(L * ((P.m + k * P.d : ℕ) : ℝ))) := by
      have : r ^ (P.m + k * P.d) = Real.exp (((P.m + k * P.d : ℕ) : ℝ) * Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_log hr0]
      rw [this, hL]
      congr 1; ring
    rw [hpw]
    have hle : (((P.m + k * P.d : ℕ)) : ℝ) ≤ n₂ := by exact_mod_cast hlt
    have hexp : Real.exp (-(c₂ * ((P.m + k * P.d : ℕ) : ℝ) ^ α)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ((P.m + k * P.d : ℕ) : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith
    calc min c₁' (Real.exp (-(L * n₂))) * Real.exp (-(c₂ * ((P.m + k * P.d : ℕ) : ℝ) ^ α))
        ≤ Real.exp (-(L * n₂)) * 1 := by
          gcongr
          exact min_le_right _ _
      _ ≤ _ := by
          rw [mul_one]
          exact Real.exp_le_exp.2 (by nlinarith)

end BipolarBusemann.Internal.LocalLimit

end

end
