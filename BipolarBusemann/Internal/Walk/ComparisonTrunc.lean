module

public import BipolarBusemann.Internal.Walk.ComparisonStepD

/-!
# Truncation of the Doob weight and the linear weight (packet IP3, deliverable 2: uniform integrability)

With `w = (x + L_N)/(σ_L √n)`, `a = x/(σ_L √n)` and `alive = 1{x + L_j ≥ 0, j ≤ N}`:

* `linWeight x N ζ = alive · w / a`;
* `E[H · alive · (w⁺ - min(w⁺, K))] ≤ C (a² + N/n)/K` for `0 ≤ H ≤ C`, a bound uniform in `n, x`
  (`abs_integral_trunc_sub_le`): this is the uniform integrability of `U(L_{tn})/√n`, from the
  second moment `E (x + L_N)² = x² + N σ_L²`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The rescaled weight `(x + L_N)/(σ_L √n)`. -/
def wgtW (n x N : ℕ) (ζ : ℕ → Step) : ℝ :=
  ((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ))

/-- The discrete survival indicator `1{x + L_j ≥ 0, j ≤ N}`. -/
def aliveI (x N : ℕ) (ζ : ℕ → Step) : ℝ :=
  if ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ζ then 1 else 0

theorem measurable_aliveI (x N : ℕ) : Measurable (aliveI x N) := by
  unfold aliveI
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {ω : ℕ → Step | ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ω} =
      ⋂ j ∈ Finset.range (N + 1), {ω | 0 ≤ (x : ℤ) + Lsum Lstep j ω} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ =>
    measurableSet_le measurable_const (measurable_const.add (measurable_Lsum Lstep j))

theorem measurable_wgtW (n x N : ℕ) : Measurable (wgtW W n x N) := by
  unfold wgtW
  have : Measurable fun ω : ℕ → Step => ((Lsum Lstep N ω : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_Lsum Lstep N)
  exact (measurable_const.add this).div_const _

theorem aliveI_nonneg (x N : ℕ) (ζ : ℕ → Step) : 0 ≤ aliveI x N ζ := by
  unfold aliveI; split_ifs <;> norm_num

theorem aliveI_le_one (x N : ℕ) (ζ : ℕ → Step) : aliveI x N ζ ≤ 1 := by
  unfold aliveI; split_ifs <;> norm_num

theorem wgtW_nonneg_of_alive {n x N : ℕ} {ζ : ℕ → Step} (h : aliveI x N ζ = 1) :
    0 ≤ wgtW W n x N ζ := by
  unfold aliveI at h
  by_cases hal : ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ζ
  · have := hal N le_rfl
    have : (0 : ℝ) ≤ (x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ) := by exact_mod_cast this
    unfold wgtW
    have := Real.sqrt_nonneg (n : ℝ)
    have := (sigmaL_pos W).le
    positivity
  · rw [if_neg hal] at h; norm_num at h

theorem linWeight_eq {n x : ℕ} (hn : 0 < n) (hx : 1 ≤ x) (N : ℕ) (ζ : ℕ → Step) :
    linWeight x N ζ = aliveI x N ζ * max (wgtW W n x N ζ) 0 /
      ((x : ℝ) / (W.sigmaL * √(n : ℝ))) := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold linWeight aliveI
  by_cases hal : ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ζ
  · rw [if_pos hal, if_pos hal]
    have hw : 0 ≤ wgtW W n x N ζ := wgtW_nonneg_of_alive W (by unfold aliveI; rw [if_pos hal])
    rw [max_eq_left hw]
    unfold wgtW
    field_simp
  · rw [if_neg hal, if_neg hal]; simp

theorem integral_sq_wgtW {n : ℕ} (hn : 0 < n) (x N : ℕ) :
    ∫ ζ, wgtW W n x N ζ ^ 2 ∂W.lawN = ((x : ℝ) / (W.sigmaL * √(n : ℝ))) ^ 2 + (N : ℝ) / n :=
  integral_sq_wgt W hn x N

theorem integrable_sq_wgtW {n : ℕ} (hn : 0 < n) (x N : ℕ) :
    Integrable (fun ζ ↦ wgtW W n x N ζ ^ 2) W.lawN := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have := (integrable_sq_shift_Lsum W (x : ℝ) N).div_const ((W.sigmaL * √(n : ℝ)) ^ 2)
  refine this.congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
  simp only [wgtW, div_pow]

theorem integrable_wgtW (n x N : ℕ) : Integrable (wgtW W n x N) W.lawN :=
  (integrable_shift_Lsum W (x : ℝ) N).div_const _

/-- **Uniform integrability of the Doob weight (deliverable 2).**  For `0 ≤ H ≤ C` measurable and
`K > 0`, the truncation error of `E[H · alive · w⁺]` is at most `C (a² + N/n)/K`. -/
theorem integral_trunc_sub_le {n : ℕ} (hn : 0 < n) (x N : ℕ) {H : (ℕ → Step) → ℝ}
    (hHm : Measurable H) {C : ℝ} (hH0 : ∀ ζ, 0 ≤ H ζ) (hHC : ∀ ζ, H ζ ≤ C) {K : ℝ} (hK : 0 < K) :
    0 ≤ ∫ ζ, H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) ∂W.lawN -
        ∫ ζ, H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ) ∂W.lawN ∧
    ∫ ζ, H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) ∂W.lawN -
        ∫ ζ, H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ) ∂W.lawN ≤
      C * (((x : ℝ) / (W.sigmaL * √(n : ℝ))) ^ 2 + (N : ℝ) / n) / K := by
  have hC : 0 ≤ C := (hH0 (fun _ ↦ Step.east)).trans (hHC _)
  have hwm := measurable_wgtW W n x N
  have hal := measurable_aliveI x N
  have hint1 : Integrable (fun ζ ↦ H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ)) W.lawN := by
    refine ((integrable_wgtW W n x N).abs.const_mul C).mono'
      (hHm.mul ((hwm.max measurable_const).mul hal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH0 ζ), abs_mul,
      abs_of_nonneg (le_max_right _ _), abs_of_nonneg (aliveI_nonneg x N ζ)]
    have h1 : max (wgtW W n x N ζ) 0 ≤ |wgtW W n x N ζ| := max_le (le_abs_self _) (abs_nonneg _)
    have h2 := aliveI_le_one x N ζ
    have h3 := aliveI_nonneg x N ζ
    have h4 : 0 ≤ max (wgtW W n x N ζ) 0 := le_max_right _ _
    calc H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ)
        ≤ C * (|wgtW W n x N ζ| * 1) := by
          refine mul_le_mul (hHC ζ) ?_ (by positivity) hC
          exact mul_le_mul h1 h2 h3 (abs_nonneg _)
      _ = C * |wgtW W n x N ζ| := by rw [mul_one]
  have hint2 : Integrable (fun ζ ↦ H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ))
      W.lawN := by
    refine ((integrable_wgtW W n x N).abs.const_mul C).mono'
      (hHm.mul (((hwm.max measurable_const).min measurable_const).mul hal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have h4 : 0 ≤ min (max (wgtW W n x N ζ) 0) K := le_min (le_max_right _ _) hK.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH0 ζ), abs_mul, abs_of_nonneg h4,
      abs_of_nonneg (aliveI_nonneg x N ζ)]
    have h1 : min (max (wgtW W n x N ζ) 0) K ≤ |wgtW W n x N ζ| :=
      (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
    have h2 := aliveI_le_one x N ζ
    have h3 := aliveI_nonneg x N ζ
    calc H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ)
        ≤ C * (|wgtW W n x N ζ| * 1) := by
          refine mul_le_mul (hHC ζ) ?_ (by positivity) hC
          exact mul_le_mul h1 h2 h3 (abs_nonneg _)
      _ = C * |wgtW W n x N ζ| := by rw [mul_one]
  rw [← integral_sub hint1 hint2]
  refine ⟨integral_nonneg fun ζ ↦ ?_, ?_⟩
  · simp only [Pi.zero_apply]
    have h0 := hH0 ζ
    have hal := aliveI_nonneg x N ζ
    have hmm : min (max (wgtW W n x N ζ) 0) K ≤ max (wgtW W n x N ζ) 0 := min_le_left _ _
    have : H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ) ≤
        H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmm hal) h0
    linarith
  have hint3 : Integrable (fun ζ ↦ C / K * wgtW W n x N ζ ^ 2) W.lawN :=
    (integrable_sq_wgtW W hn x N).const_mul _
  have hle : ∫ ζ, (H ζ * (max (wgtW W n x N ζ) 0 * aliveI x N ζ) -
      H ζ * (min (max (wgtW W n x N ζ) 0) K * aliveI x N ζ)) ∂W.lawN ≤
      ∫ ζ, C / K * wgtW W n x N ζ ^ 2 ∂W.lawN := by
    refine integral_mono (hint1.sub hint2) hint3 fun ζ ↦ ?_
    simp only
    set w := wgtW W n x N ζ
    have hal1 := aliveI_le_one x N ζ
    have hal0 := aliveI_nonneg x N ζ
    have e : H ζ * (max w 0 * aliveI x N ζ) - H ζ * (min (max w 0) K * aliveI x N ζ) =
        H ζ * aliveI x N ζ * (max w 0 - min (max w 0) K) := by ring
    rw [e]
    have hd : max w 0 - min (max w 0) K ≤ w ^ 2 / K := by
      by_cases hwK : max w 0 ≤ K
      · rw [min_eq_left hwK, sub_self]; positivity
      · push Not at hwK
        rw [min_eq_right hwK.le]
        have h0 : 0 ≤ max w 0 := le_max_right _ _
        have hsq : (max w 0) ^ 2 ≤ w ^ 2 := by
          rcases le_total w 0 with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]
        rw [le_div_iff₀ hK]
        nlinarith
    have hd0 : 0 ≤ max w 0 - min (max w 0) K := sub_nonneg.2 (min_le_left _ _)
    calc H ζ * aliveI x N ζ * (max w 0 - min (max w 0) K)
        ≤ C * 1 * (w ^ 2 / K) := by
          refine mul_le_mul (mul_le_mul (hHC ζ) hal1 hal0 hC) hd hd0 (by positivity)
      _ = C / K * w ^ 2 := by ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sq_wgtW W hn x N]
  ring

end BipolarBusemann.Internal.Walk
