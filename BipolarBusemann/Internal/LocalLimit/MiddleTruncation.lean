/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ConnectorRoute
public import BipolarBusemann.Internal.LocalLimit.MiddleExponents
public import BipolarBusemann.Infrastructure.Probability.Truncation

/-!
# Middle phase of Lemma A.1, steps (M1) and (M2): truncation and drift

For `W : Weights`, `y : ℕ` and `B_y = {s | ‖s.vec‖ ≤ y}` (`truncSet y`), the truncated law is
`ν_y = truncLaw W y = ν(· | B_y)`.  With `y = ⌊n^γ⌋` (`yOf γ n`) and `q = ⌊n^α⌋` (`qOf α n`):

* `nu_compl_trunc_le`: `ν(B_yᶜ) ≤ E‖X‖^{2+η} / y^{2+η}` (Markov);
* `exists_n0_pow_trunc` (**M1**): `ν(B_y)^N ≥ 1/2` for all `N ≤ n`, `n ≥ n₀`, since
  `γ(2+η) > 1`;
* `abs_integral_truncLaw_le`, `exists_n0_drift` (**M2**): for every mean-zero `f` dominated by the
  sup-norm (`IsCoord f`, e.g. the two coordinates), the mean `m_y` of `f` under `ν_y` satisfies
  `N |m_y| ≤ driftC · √n` and `N |m_y| ≤ q/8` for `N ≤ n`, `n ≥ n₀`
  (uses `γ(1+η) ≥ 1/2` and `α > 1/2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory BipolarBusemann BipolarBusemann.Internal.Walk
open BipolarBusemann.Infrastructure.Probability BipolarBusemann.Infrastructure.Arith

namespace BipolarBusemann.Internal.LocalLimit

/-- Truncation set: steps of sup-norm at most `y`. -/
def truncSet (y : ℕ) : Set Step := {s | ‖s.vec‖ ≤ (y : ℝ)}

theorem measurableSet_truncSet (y : ℕ) : MeasurableSet (truncSet y) := MeasurableSet.of_discrete

/-- The truncated step law. -/
noncomputable def truncLaw (W : Weights) (y : ℕ) : Measure Step := W.nu[|truncSet y]

/-- `E ‖X‖^{2+η}`. -/
noncomputable def momEta (W : Weights) : ℝ := ∫ s, ‖s.vec‖ ^ (2 + W.η) ∂W.nu

theorem norm_vec_eq (s : Step) : ‖s.vec‖ = (supNat s.vec : ℝ) := norm_eq_supNat _

theorem norm_vec_le_rpow (W : Weights) (s : Step) : ‖s.vec‖ ≤ ‖s.vec‖ ^ (2 + W.η) := by
  rcases Nat.eq_zero_or_pos (supNat s.vec) with h | h
  · rw [norm_vec_eq, h]; simpa using Real.rpow_nonneg le_rfl _
  · have h1 : (1 : ℝ) ≤ ‖s.vec‖ := by rw [norm_vec_eq]; exact_mod_cast h
    calc ‖s.vec‖ = ‖s.vec‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith [W.η_pos])

theorem integrable_normPow (W : Weights) : Integrable (fun s : Step => ‖s.vec‖ ^ (2 + W.η)) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  have hp : 0 ≤ 2 + W.η := by linarith [W.η_pos]
  cases s with
  | east => simp [mom, Step.vec]
  | face x y =>
    have hn : ‖(Step.face x y).vec‖ = max (x : ℝ) (y : ℝ) := by
      simp [Step.vec, Prod.norm_def]
    rw [hn]
    have hle : (max (x : ℝ) (y : ℝ)) ^ (2 + W.η) ≤ ((x : ℝ) + 1) ^ (2 + W.η) +
        ((y : ℝ) + 1) ^ (2 + W.η) := by
      rcases le_total (x : ℝ) y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by linarith) hp)
      · rw [max_eq_left h]
        exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow (by positivity) (by linarith) hp) (Real.rpow_nonneg (by positivity) _)
    calc ‖(max (x : ℝ) (y : ℝ)) ^ (2 + W.η)‖ₑ
        = ENNReal.ofReal ((max (x : ℝ) (y : ℝ)) ^ (2 + W.η)) :=
          Real.enorm_of_nonneg (Real.rpow_nonneg (by positivity) _)
      _ ≤ ENNReal.ofReal (((x : ℝ) + 1) ^ (2 + W.η) + ((y : ℝ) + 1) ^ (2 + W.η)) :=
          ENNReal.ofReal_le_ofReal hle
      _ = 1 * mom W.η (Step.face x y) := by
          rw [one_mul, mom, ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (by positivity) _), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ENNReal.ofReal_add (by positivity) (by norm_num),
            ENNReal.ofReal_add (by positivity) (by norm_num)]
          simp


theorem norm_vec_rpow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : Step) :
    ‖s.vec‖ ^ a ≤ ‖s.vec‖ ^ b := by
  rcases Nat.eq_zero_or_pos (supNat s.vec) with h | h
  · rw [norm_vec_eq, h]
    simp [Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
  · have h1 : (1 : ℝ) ≤ ‖s.vec‖ := by rw [norm_vec_eq]; exact_mod_cast h
    exact Real.rpow_le_rpow_of_exponent_le h1 hab

/-- A function dominated by the sup-norm of the step. -/
def IsCoord (f : Step → ℝ) : Prop := ∀ s, |f s| ≤ ‖s.vec‖

theorem isCoord_fst : IsCoord (fun s : Step => (s.vec.1 : ℝ)) := fun s => by
  simpa [Int.norm_eq_abs] using norm_fst_le s.vec

theorem isCoord_snd : IsCoord (fun s : Step => (s.vec.2 : ℝ)) := fun s => by
  simpa [Int.norm_eq_abs] using norm_snd_le s.vec

theorem IsCoord.integrable (W : Weights) {f : Step → ℝ} (hf : IsCoord f) :
    Integrable f W.nu :=
  (integrable_normPow W).mono' (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all _ fun s => by
      have := (hf s).trans (norm_vec_le_rpow W s)
      simpa using this)

theorem IsCoord.integrable_sq (W : Weights) {f : Step → ℝ} (hf : IsCoord f) :
    Integrable (fun s => f s ^ 2) W.nu :=
  (integrable_normPow W).mono' ((measurable_of_countable f).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun s => by
      have h1 : f s ^ 2 ≤ ‖s.vec‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf s) 2
      have h2 : ‖s.vec‖ ^ (2 : ℝ) ≤ ‖s.vec‖ ^ (2 + W.η) :=
        norm_vec_rpow_le (by norm_num) (by linarith [W.η_pos]) s
      rw [Real.rpow_two] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h1.trans h2)

theorem nu_compl_trunc_le (W : Weights) {y : ℕ} (hy : 0 < y) :
    (W.nu (truncSet y)ᶜ).toReal ≤ momEta W / (y : ℝ) ^ (2 + W.η) := by
  have hp : 0 < 2 + W.η := by linarith [W.η_pos]
  have hε : 0 < (y : ℝ) ^ (2 + W.η) := Real.rpow_pos_of_pos (by exact_mod_cast hy) _
  have h := mul_meas_ge_le_integral_of_nonneg (μ := W.nu) (f := fun s : Step => ‖s.vec‖ ^ (2 + W.η))
    (ae_of_all _ fun s => Real.rpow_nonneg (norm_nonneg _) _) (integrable_normPow W)
    ((y : ℝ) ^ (2 + W.η))
  rw [le_div_iff₀ hε, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) h
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun s hs => ?_)
  simp only [truncSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs
  exact Real.rpow_le_rpow (by positivity) hs.le hp.le

theorem half_le_pow_trunc (W : Weights) {y N : ℕ} (hy : 0 < y)
    (h : (N : ℝ) * (momEta W / (y : ℝ) ^ (2 + W.η)) ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ((W.nu (truncSet y)).toReal) ^ N := by
  have hc := nu_compl_trunc_le W hy
  have hcomp : (W.nu (truncSet y)ᶜ).toReal = 1 - (W.nu (truncSet y)).toReal := by
    have := probReal_compl_eq_one_sub (μ := W.nu) (measurableSet_truncSet y)
    simpa [measureReal_def] using this
  have hb := one_add_mul_le_pow (a := -(W.nu (truncSet y)ᶜ).toReal) (by
    have : (W.nu (truncSet y)ᶜ).toReal ≤ 1 := by
      rw [hcomp]; linarith [ENNReal.toReal_nonneg (a := W.nu (truncSet y))]
    linarith) N
  have e : 1 + -(W.nu (truncSet y)ᶜ).toReal = (W.nu (truncSet y)).toReal := by
    rw [hcomp]; ring
  rw [e] at hb
  have hN : (N : ℝ) * (W.nu (truncSet y)ᶜ).toReal ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N)) h
  linarith

theorem abs_integral_truncLaw_le (W : Weights) {f : Step → ℝ} (hf : IsCoord f)
    (h0 : ∫ s, f s ∂W.nu = 0) {y : ℕ} (hy : 0 < y) (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal) :
    |∫ s, f s ∂truncLaw W y| ≤ 2 * momEta W / (y : ℝ) ^ (1 + W.η) := by
  have hfi := hf.integrable W
  have hBm := measurableSet_truncSet y
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : 0 < (y : ℝ) ^ (1 + W.η) := Real.rpow_pos_of_pos hyR _
  have hsplit := integral_add_compl hBm hfi
  rw [h0] at hsplit
  have hg : Integrable (fun s : Step => ‖s.vec‖ ^ (2 + W.η) / (y : ℝ) ^ (1 + W.η)) W.nu :=
    (integrable_normPow W).div_const _
  have hbound : |∫ s in (truncSet y)ᶜ, f s ∂W.nu| ≤ momEta W / (y : ℝ) ^ (1 + W.η) := by
    have h1 : ‖∫ s in (truncSet y)ᶜ, f s ∂W.nu‖ ≤
        ∫ s in (truncSet y)ᶜ, ‖s.vec‖ ^ (2 + W.η) / (y : ℝ) ^ (1 + W.η) ∂W.nu := by
      refine norm_integral_le_of_norm_le hg.integrableOn ?_
      refine ae_restrict_of_forall_mem hBm.compl fun s hs => ?_
      simp only [truncSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs
      rw [Real.norm_eq_abs, le_div_iff₀ hy1]
      have h2 : (y : ℝ) ^ (1 + W.η) ≤ ‖s.vec‖ ^ (1 + W.η) :=
        Real.rpow_le_rpow hyR.le hs.le (by linarith [W.η_pos])
      have h3 : ‖s.vec‖ ^ (2 + W.η) = ‖s.vec‖ * ‖s.vec‖ ^ (1 + W.η) := by
        rw [show (2 + W.η) = 1 + (1 + W.η) by ring, Real.rpow_add (hyR.trans hs), Real.rpow_one]
      rw [h3]
      calc |f s| * (y : ℝ) ^ (1 + W.η) ≤ ‖s.vec‖ * (y : ℝ) ^ (1 + W.η) :=
            mul_le_mul_of_nonneg_right (hf s) hy1.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h2 : ∫ s in (truncSet y)ᶜ, ‖s.vec‖ ^ (2 + W.η) / (y : ℝ) ^ (1 + W.η) ∂W.nu ≤
        ∫ s, ‖s.vec‖ ^ (2 + W.η) / (y : ℝ) ^ (1 + W.η) ∂W.nu :=
      setIntegral_le_integral hg (ae_of_all _ fun s => by positivity)
    have h3 : ∫ s, ‖s.vec‖ ^ (2 + W.η) / (y : ℝ) ^ (1 + W.η) ∂W.nu =
        momEta W / (y : ℝ) ^ (1 + W.η) := integral_div _ _
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (h2.trans h3.le)
  unfold truncLaw
  rw [integral_cond_eq, abs_mul, abs_inv, abs_of_nonneg ENNReal.toReal_nonneg]
  have hE : ∫ s in truncSet y, f s ∂W.nu = -∫ s in (truncSet y)ᶜ, f s ∂W.nu := by linarith
  rw [hE, abs_neg]
  calc ((W.nu (truncSet y)).toReal)⁻¹ * |∫ s in (truncSet y)ᶜ, f s ∂W.nu|
      ≤ 2 * (momEta W / (y : ℝ) ^ (1 + W.η)) := by
        refine mul_le_mul ?_ hbound (abs_nonneg _) (by norm_num)
        calc ((W.nu (truncSet y)).toReal)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hB
          _ = 2 := by norm_num
    _ = _ := by ring

/-! ### The parameters `y = ⌊n^γ⌋`, `q = ⌊n^α⌋` -/

/-- The truncation level `y = ⌊n^γ⌋`. -/
noncomputable def yOf (γ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ γ⌋₊

/-- The radius parameter `q = ⌊n^α⌋`. -/
noncomputable def qOf (α : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ α⌋₊

theorem yOf_pos {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) : 0 < yOf γ n := by
  unfold yOf
  exact Nat.floor_pos.2 (one_le_natCast_rpow hn hγ)

theorem half_rpow_le_yOf {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ γ / 2 ≤ (yOf γ n : ℝ) := half_le_floor_nat (one_le_natCast_rpow hn hγ)

theorem half_rpow_le_qOf {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ α / 2 ≤ (qOf α n : ℝ) := half_le_floor_nat (one_le_natCast_rpow hn hα)

theorem yOf_le {γ : ℝ} (_hγ : 0 ≤ γ) (n : ℕ) : (yOf γ n : ℝ) ≤ (n : ℝ) ^ γ :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem qOf_le {α : ℝ} (_hα : 0 ≤ α) (n : ℕ) : (qOf α n : ℝ) ≤ (n : ℝ) ^ α :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem inv_yOf_rpow_le {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    1 / (yOf γ n : ℝ) ^ t ≤ 2 ^ t * (n : ℝ) ^ (-(γ * t)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := half_rpow_le_yOf hγ hn
  have h2 : ((n : ℝ) ^ γ / 2) ^ t ≤ (yOf γ n : ℝ) ^ t :=
    Real.rpow_le_rpow (by positivity) h1 ht.le
  have h3 : ((n : ℝ) ^ γ / 2) ^ t = (n : ℝ) ^ (γ * t) / 2 ^ t := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn0.le]
  have h4 : (0 : ℝ) < (n : ℝ) ^ (γ * t) / 2 ^ t := by positivity
  calc 1 / (yOf γ n : ℝ) ^ t ≤ 1 / ((n : ℝ) ^ (γ * t) / 2 ^ t) := by
        rw [← h3] at h4 ⊢; exact one_div_le_one_div_of_le h4 h2
    _ = 2 ^ t * (n : ℝ) ^ (-(γ * t)) := by
        rw [Real.rpow_neg hn0.le]; field_simp

/-- The drift constant: `N |m_y| ≤ driftC · √n` for `N ≤ n`. -/
noncomputable def driftC (W : Weights) : ℝ := 2 ^ (2 + W.η) * momEta W

theorem momEta_nonneg (W : Weights) : 0 ≤ momEta W :=
  integral_nonneg fun s => Real.rpow_nonneg (norm_nonneg _) _

theorem driftC_nonneg (W : Weights) : 0 ≤ driftC W :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (momEta_nonneg W)

open Filter in
/-- **(M1)** `ν(B_y)^N ≥ 1/2` for all `N ≤ n`, `n ≥ n₀`, `y = ⌊n^γ⌋`. -/
theorem exists_n0_pow_trunc (W : Weights) {α γ : ℝ} (hw : MiddleWindow W.η α γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ ∀ N ≤ n,
      (1 / 2 : ℝ) ≤ ((W.nu (truncSet (yOf γ n))).toReal) ^ N := by
  have hb : 0 < γ * (2 + W.η) - 1 := by linarith [hw.one_lt_gamma_mul]
  have ev := eventually_const_mul_rpow_neg_le hb (2 ^ (2 + W.η) * momEta W) (1 / 2) (by norm_num)
  obtain ⟨n₀, h⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ev)
  refine ⟨n₀, fun n hn => ⟨(h n hn).1, fun N hN => ?_⟩⟩
  have hn1 : 1 ≤ n := (h n hn).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy := yOf_pos hw.gamma_pos.le hn1
  have hM := momEta_nonneg W
  refine half_le_pow_trunc W hy ?_
  have h1 := inv_yOf_rpow_le hw.gamma_pos.le hn1 (t := 2 + W.η) (by linarith [W.η_pos])
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
  calc (N : ℝ) * (momEta W / (yOf γ n : ℝ) ^ (2 + W.η))
      = (N : ℝ) * (momEta W * (1 / (yOf γ n : ℝ) ^ (2 + W.η))) := by ring
    _ ≤ (n : ℝ) * (momEta W * (2 ^ (2 + W.η) * (n : ℝ) ^ (-(γ * (2 + W.η))))) := by
        gcongr
    _ = (2 ^ (2 + W.η) * momEta W) * (n : ℝ) ^ (-(γ * (2 + W.η) - 1)) := by
        rw [show -(γ * (2 + W.η) - 1) = -(γ * (2 + W.η)) + 1 by ring,
          Real.rpow_add hn0, Real.rpow_one]
        ring
    _ ≤ 1 / 2 := (h n hn).2

open Filter in
/-- **(M2)** the drift of the truncated law: `N |m_y| ≤ driftC · √n` and `≤ q/8` for `N ≤ n`
and `n ≥ n₀`. -/
theorem exists_n0_drift (W : Weights) {α γ : ℝ} (hw : MiddleWindow W.η α γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N ≤ n, ∀ f : Step → ℝ, IsCoord f → ∫ s, f s ∂W.nu = 0 →
      (N : ℝ) * |∫ s, f s ∂truncLaw W (yOf γ n)| ≤ driftC W * Real.sqrt n ∧
      (N : ℝ) * |∫ s, f s ∂truncLaw W (yOf γ n)| ≤ (qOf α n : ℝ) / 8 := by
  obtain ⟨n₁, h1⟩ := exists_n0_pow_trunc W hw
  have hb : 0 < α - 1 / 2 := by linarith [hw.alpha_gt_half]
  have ev := eventually_const_mul_rpow_neg_le hb (driftC W) (1 / 16) (by norm_num)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ev
  refine ⟨max n₁ n₂, fun n hn N hN f hf h0 => ?_⟩
  have hn1 := h1 n (le_trans (le_max_left _ _) hn)
  have hn1' : 1 ≤ n := hn1.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hq := half_rpow_le_qOf hw.alpha_pos.le hn1'
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hkey : driftC W * Real.sqrt n ≤ (qOf α n : ℝ) / 8 := by
    have h3 := h2 n (le_trans (le_max_right _ _) hn)
    have e : driftC W * Real.sqrt n = (driftC W * (n : ℝ) ^ (-(α - 1 / 2))) * (n : ℝ) ^ α := by
      rw [hsq, mul_assoc, ← Real.rpow_add hn0]
      congr 2; ring
    rw [e]
    have := Real.rpow_nonneg hn0.le α
    nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  suffices hmain : (N : ℝ) * |∫ s, f s ∂truncLaw W (yOf γ n)| ≤ driftC W * Real.sqrt n from
    ⟨hmain, hmain.trans hkey⟩
  rcases Nat.eq_zero_or_pos N with hN' | hN'
  · subst hN'
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (driftC_nonneg W) (Real.sqrt_nonneg _)
  have hy := yOf_pos hw.gamma_pos.le hn1'
  have hB : 1 / 2 ≤ (W.nu (truncSet (yOf γ n))).toReal := by
    have hp := hn1.2 N hN
    have hp1 : (W.nu (truncSet (yOf γ n))).toReal ≤ 1 := by
      have : W.nu (truncSet (yOf γ n)) ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    exact hp.trans (pow_le_of_le_one ENNReal.toReal_nonneg hp1 hN'.ne')
  have hM := momEta_nonneg W
  have hm := abs_integral_truncLaw_le W hf h0 hy hB
  have hinv := inv_yOf_rpow_le hw.gamma_pos.le hn1' (t := 1 + W.η) (by linarith [W.η_pos])
  have hN'' : (N : ℝ) ≤ n := by exact_mod_cast hN
  calc (N : ℝ) * |∫ s, f s ∂truncLaw W (yOf γ n)|
      ≤ (n : ℝ) * (2 * momEta W / (yOf γ n : ℝ) ^ (1 + W.η)) := by
        gcongr
    _ = (n : ℝ) * (2 * momEta W * (1 / (yOf γ n : ℝ) ^ (1 + W.η))) := by ring
    _ ≤ (n : ℝ) * (2 * momEta W * (2 ^ (1 + W.η) * (n : ℝ) ^ (-(γ * (1 + W.η))))) := by
        gcongr
    _ = driftC W * (n : ℝ) ^ (1 - γ * (1 + W.η)) := by
        have e2 : (2 : ℝ) ^ (2 + W.η) = 2 * 2 ^ (1 + W.η) := by
          rw [show (2 + W.η) = 1 + (1 + W.η) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
        rw [show 1 - γ * (1 + W.η) = 1 + -(γ * (1 + W.η)) by ring, Real.rpow_add hn0,
          Real.rpow_one, driftC, e2]
        ring
    _ ≤ driftC W * (n : ℝ) ^ (1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (driftC_nonneg W)
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1') ?_
        linarith [hw.half_le_gamma_mul]
    _ = driftC W * Real.sqrt n := by rw [hsq]

end BipolarBusemann.Internal.LocalLimit

end
