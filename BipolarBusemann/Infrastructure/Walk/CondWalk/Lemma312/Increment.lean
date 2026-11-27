/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Variance
public import BipolarBusemann.Infrastructure.Probability.MartingaleLowerBound

/-!
# The martingale increments `ξ_j = rstep(ω_j) + D(L̂_j)` under `P̂₀` (TB5, part 1)

`D(l) = -∫ rstep d(q̂ l) ∈ [0, C_D]` (`Dstep_nonneg`, `Dstep_le`).  The increments
`incr j ω = rstep (ω j) + D (L_j(ω))` satisfy, with respect to the coordinate filtration under `P̂₀`:
measurability (`stronglyMeasurable_incr`), the domination `|ξ_j| ≤ |rstep (ω j)| + C_D`,
the mean-zero property (`condExp_incr`), the conditional second moment
`E[ξ_j² | ℱ_j] = xiVar (L_j)` (`condExp_incr_sq`), and the moment bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem rDriftConst_nonneg : 0 ≤ rDriftConst q lstep rstep :=
  integral_nonneg fun s => by positivity

theorem Dstep_nonneg (hR : RStepData q lstep rstep) (l : ℕ) : 0 ≤ Dstep q lstep rstep l :=
  neg_integral_rstep_qHat_nonneg hR l

theorem Dstep_le (hR : RStepData q lstep rstep) (l : ℕ) :
    Dstep q lstep rstep l ≤ rDriftConst q lstep rstep := by
  have h := neg_integral_rstep_qHat_le hR l
  have hU := one_le_renewalU (p := q.map lstep) l
  have h0 := rDriftConst_nonneg (q := q) (lstep := lstep) (rstep := rstep)
  refine h.trans ?_
  exact div_le_self h0 hU

/-- Domination function `B s = |rstep s| + C_D`. -/
def bound (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (s : α) : ℝ :=
  |(rstep s : ℝ)| + rDriftConst q lstep rstep

theorem bound_nonneg (s : α) : 0 ≤ bound q lstep rstep s :=
  add_nonneg (abs_nonneg _) rDriftConst_nonneg

theorem abs_add_Dstep_le (hR : RStepData q lstep rstep) (l : ℕ) (s : α) :
    |(rstep s : ℝ) + Dstep q lstep rstep l| ≤ bound q lstep rstep s := by
  have h0 := Dstep_nonneg hR l
  have h1 := Dstep_le hR l
  unfold bound
  calc |(rstep s : ℝ) + Dstep q lstep rstep l| ≤ |(rstep s : ℝ)| + |Dstep q lstep rstep l| :=
        abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg h0]; linarith

/-- The martingale increment `ξ_j = rstep (ω j) + D (L_j)`. -/
def incr (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (j : ℕ) (ω : ℕ → α) : ℝ :=
  (rstep (ω j) : ℝ) + Dstep q lstep rstep (level lstep 0 j ω)

theorem abs_incr_le (hR : RStepData q lstep rstep) (j : ℕ) (ω : ℕ → α) :
    |incr q lstep rstep j ω| ≤ bound q lstep rstep (ω j) :=
  abs_add_Dstep_le hR _ _

theorem stronglyMeasurable_incr (j : ℕ) :
    StronglyMeasurable[(coordFiltration α) (j + 1)] (incr q lstep rstep j) := by
  have : incr q lstep rstep j = fun ω => (fun w : Fin (j + 1) → α =>
      (rstep (w (Fin.last j)) : ℝ) +
        Dstep q lstep rstep (((0 : ℕ) + wordSum lstep j w : ℤ).toNat)) (restr (j + 1) ω) := by
    funext ω
    simp only [incr, level, restr, Fin.val_last]
    rw [Lsum_eq_wordSum (lstep := lstep) (Nat.le_succ j) ω]
    rfl
  rw [this]
  exact stronglyMeasurable_restr_comp (α := α) (j + 1) (fun w : Fin (j + 1) → α =>
      (rstep (w (Fin.last j)) : ℝ) +
        Dstep q lstep rstep (((0 : ℕ) + wordSum lstep j w : ℤ).toNat))

theorem measurable_incr (j : ℕ) : Measurable (incr q lstep rstep j) :=
  (stronglyMeasurable_incr (q := q) (lstep := lstep) (rstep := rstep) j |>.mono
    ((coordFiltration α).le (j + 1))).measurable

variable (hR : RStepData q lstep rstep)
include hR

theorem integrable_rstep_sq_of_moment {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    Integrable (fun s => (rstep s : ℝ) ^ 2) q :=
  (Probability.integrable_of_integrable_rpow (measurable_of_countable _).aestronglyMeasurable hη
    hmom).2

theorem integrable_bound_sq {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    Integrable (fun s => bound q lstep rstep s ^ 2) q := by
  have hsq := integrable_rstep_sq_of_moment hR hη hmom
  have : (fun s => bound q lstep rstep s ^ 2) =
      fun s => (rstep s : ℝ) ^ 2 + 2 * rDriftConst q lstep rstep * |(rstep s : ℝ)| +
        rDriftConst q lstep rstep ^ 2 := by
    funext s; unfold bound; rw [add_sq, sq_abs]; ring
  rw [this]
  exact (hsq.add (hR.integrable_rstep.abs.const_mul _)).add (integrable_const _)

theorem integrable_bound_rpow {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    Integrable (fun s => bound q lstep rstep s ^ (2 + η)) q := by
  have key : ∀ s, bound q lstep rstep s ^ (2 + η) ≤
      2 ^ (2 + η) * (|(rstep s : ℝ)| ^ (2 + η) + rDriftConst q lstep rstep ^ (2 + η)) := by
    intro s
    have ha := abs_nonneg (rstep s : ℝ)
    have hc := rDriftConst_nonneg (q := q) (lstep := lstep) (rstep := rstep)
    have h1 : bound q lstep rstep s ≤ 2 * max |(rstep s : ℝ)| (rDriftConst q lstep rstep) := by
      unfold bound
      have := le_max_left |(rstep s : ℝ)| (rDriftConst q lstep rstep)
      have := le_max_right |(rstep s : ℝ)| (rDriftConst q lstep rstep)
      linarith
    have h2 : bound q lstep rstep s ^ (2 + η) ≤ (2 * max |(rstep s : ℝ)| (rDriftConst q lstep rstep)) ^ (2 + η) :=
      Real.rpow_le_rpow (bound_nonneg s) h1 (by linarith)
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases max_choice |(rstep s : ℝ)| (rDriftConst q lstep rstep) with h | h
    · rw [h]; have := Real.rpow_nonneg hc (2 + η); linarith
    · rw [h]; have := Real.rpow_nonneg ha (2 + η); linarith
  refine ((hmom.add (integrable_const (rDriftConst q lstep rstep ^ (2 + η)))).const_mul
    (2 ^ (2 + η))).mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (bound_nonneg s) _)]
  exact key s

theorem integrable_incr_rpow {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    Integrable (fun ω => |incr q lstep rstep j ω| ^ (2 + η)) (Phat q lstep 0) := by
  refine (integrable_eval (integrable_bound_rpow hR hη hmom) 0 j).mono'
    (Measurable.pow_const (continuous_abs.measurable.comp
      (measurable_incr (q := q) (lstep := lstep) (rstep := rstep) j)) (2 + η)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_incr_le hR j ω) (by linarith)

/-- The unconditional `(2+η)`-moment bound `C = 3 ∫ B^{2+η} dq`. -/
theorem integral_incr_rpow_le {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    ∫ ω, |incr q lstep rstep j ω| ^ (2 + η) ∂(Phat q lstep 0) ≤
      3 * ∫ s, bound q lstep rstep s ^ (2 + η) ∂q := by
  have hB := integrable_bound_rpow hR hη hmom
  have h1 : ∫ ω, |incr q lstep rstep j ω| ^ (2 + η) ∂(Phat q lstep 0) ≤
      ∫ ω, bound q lstep rstep (ω j) ^ (2 + η) ∂(Phat q lstep 0) :=
    integral_mono (integrable_incr_rpow hR hη hmom j) (integrable_eval hB 0 j) fun ω =>
      Real.rpow_le_rpow (abs_nonneg _) (abs_incr_le hR j ω) (by linarith)
  refine h1.trans ?_
  have e := integral_map (μ := Phat q lstep 0) (φ := fun ω : ℕ → α => ω j)
    (f := fun s => bound q lstep rstep s ^ (2 + η)) (measurable_pi_apply j).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [← e]
  have h3 := integral_mono_measure (map_eval_le (q := q) (lstep := lstep) 0 j)
    (Filter.Eventually.of_forall fun s => Real.rpow_nonneg (bound_nonneg s) _)
    (hB.smul_measure (by simp : (3 : ℝ≥0∞) ≠ ⊤))
  rw [integral_smul_measure] at h3
  simpa using h3

/-- `E[ξ_j | ℱ_j] = 0`. -/
theorem condExp_incr (j : ℕ) :
    (Phat q lstep 0)[incr q lstep rstep j | (coordFiltration α) j] =ᵐ[Phat q lstep 0] 0 := by
  have hB : Integrable (bound q lstep rstep) q :=
    hR.integrable_rstep.abs.add (integrable_const _)
  have h := condExp_step_level (q := q) (lstep := lstep) 0 j
    (G := fun l s => (rstep s : ℝ) + Dstep q lstep rstep l) hB
    (fun l s => abs_add_Dstep_le hR l s)
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  have hi := integrable_qHat (q := q) (lstep := lstep) (level lstep 0 j ω) hR.integrable_rstep
  rw [integral_add hi (integrable_const _)]
  simp [Dstep]

/-- `E[ξ_j² | ℱ_j] = xiVar (L_j)`. -/
theorem condExp_incr_sq {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (j : ℕ) :
    (Phat q lstep 0)[fun ω => incr q lstep rstep j ω ^ 2 | (coordFiltration α) j]
      =ᵐ[Phat q lstep 0] fun ω => xiVar q lstep rstep (level lstep 0 j ω) := by
  have h := condExp_step_level (q := q) (lstep := lstep) 0 j
    (G := fun l s => ((rstep s : ℝ) + Dstep q lstep rstep l) ^ 2)
    (B := fun s => bound q lstep rstep s ^ 2) (integrable_bound_sq hR hη hmom)
    (fun l s => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_Dstep_le hR l s) 2 |>.trans' (by rw [sq_abs]))
  exact h

/-- The conditional variance is bounded: `xiVar l ≤ V`. -/
theorem xiVar_le {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) (l : ℕ) :
    xiVar q lstep rstep l ≤ 3 * ∫ s, bound q lstep rstep s ^ 2 ∂q := by
  have hB2 := integrable_bound_sq hR hη hmom
  have h1 : xiVar q lstep rstep l ≤ ∫ s, bound q lstep rstep s ^ 2 ∂(qHat q lstep l) := by
    unfold xiVar
    refine integral_mono (integrable_qHat l (integrable_sq_shift hR
      (integrable_rstep_sq_of_moment hR hη hmom) _)) (integrable_qHat l hB2) fun s => ?_
    have := abs_add_Dstep_le hR l s
    calc ((rstep s : ℝ) + Dstep q lstep rstep l) ^ 2 = |(rstep s : ℝ) + Dstep q lstep rstep l| ^ 2 :=
          (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  refine h1.trans ?_
  have h3 := integral_mono_measure (qHat_le_three_smul (q := q) (lstep := lstep) l)
    (Filter.Eventually.of_forall fun s => sq_nonneg (bound q lstep rstep s))
    (hB2.smul_measure (by simp : (3 : ℝ≥0∞) ≠ ⊤))
  rw [integral_smul_measure] at h3
  simpa using h3

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
