module

public import BipolarBusemann.Infrastructure.Brownian.Reflection
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The BES(3) kernel and the law of the norm of a shifted Gaussian vector in `ℝ³`

Packet IP2, part B2 (analytic core).  For `s > 0`, let `ν_s = N(0,s)^{⊗3}` on `Fin 3 → ℝ`.

* `besDens s a y`: the BES(3) transition density, `q_s(a, y) = (y/a) p⁰_s(a, y)` for `a ≠ 0` and the
  `χ₃` density `(2/s) y² g_s(y)` for `a = 0`; `besKernel s` is the kernel on `(0,∞)` it defines.
* `law_sumSq`: the law of `‖v + Z‖²` under `ν_s` equals the law of `y²` under `besKernel s ‖v‖`
  (the characteristic function of `‖v + Z‖²` is computed from the complex Gaussian integral
  `integral_cexp_quadratic`, and that of the kernel from Stein's lemma `stein_complex`);
* `law_norm_add`: `ν_s {z | ‖v + z‖ ∈ G} = besKernel s ‖v‖ G`; in particular the law depends on `v` only
  through `‖v‖`, with no rotation argument.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- `b = 1/(2s) - iθ`. -/
noncomputable def gaussB (s : ℝ≥0) (θ : ℝ) : ℂ := ((2 * (s : ℝ))⁻¹ : ℝ) - θ * I

lemma gaussB_re (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) : 0 < (gaussB s θ).re := by
  have : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  simp [gaussB]; positivity

lemma gaussB_ne (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) : gaussB s θ ≠ 0 := by
  intro h; have := gaussB_re s hs θ; rw [h] at this; simp at this

/-- Normalising constant. -/
noncomputable def gaussK (s : ℝ≥0) (θ : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹ * (Real.pi / gaussB s θ) ^ (1 / 2 : ℂ)

lemma integral_gaussian_cexp (s : ℝ≥0) (hs : s ≠ 0) (θ c : ℝ) :
    ∫ z, cexp (θ * I * (c + z) ^ 2) ∂(gaussianReal 0 s) =
      gaussK s θ * cexp (θ * I * c ^ 2 / (2 * s * gaussB s θ)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hb := gaussB_ne s hs θ
  rw [integral_gaussianReal_eq_integral_smul hs]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 s x • cexp (θ * I * (c + x) ^ 2) =
      (Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹ *
        cexp (-gaussB s θ * x ^ 2 + (2 * θ * I * c) * x + θ * I * c ^ 2) := by
    intro x
    rw [Complex.real_smul, gaussianPDFReal_def]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [gaussB]
    push_cast
    field_simp
    ring
  simp_rw [h1, integral_const_mul]
  rw [integral_cexp_quadratic (by simpa [gaussB, hs'] using by positivity)]
  unfold gaussK
  simp only [neg_neg]
  have hbd : gaussB s θ + θ * I = ((2 * (s : ℂ))⁻¹) := by
    simp only [gaussB]; push_cast; ring
  have hsC : (s : ℂ) ≠ 0 := by simpa using hs
  have key : (θ : ℂ) * I * c ^ 2 - (2 * θ * I * c) ^ 2 / (4 * -gaussB s θ) =
      θ * I * c ^ 2 / (2 * s * gaussB s θ) := by
    have e : (θ : ℂ) * I * c ^ 2 - (2 * θ * I * c) ^ 2 / (4 * -gaussB s θ) =
        (θ * I * c ^ 2) * (gaussB s θ + θ * I) / gaussB s θ := by
      field_simp
      ring_nf
    rw [e, hbd]
    field_simp
  rw [key]
  ring

lemma gaussK_sq (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) :
    gaussK s θ ^ 2 = (2 * (s : ℂ) * gaussB s θ)⁻¹ := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hb := gaussB_ne s hs θ
  have hsC : (s : ℂ) ≠ 0 := by simpa using hs
  unfold gaussK
  rw [mul_pow]
  have h1 : ((Real.sqrt (2 * Real.pi * s) : ℝ) : ℂ) ^ 2 = 2 * Real.pi * s := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [inv_pow, h1]
  have h3 : ((Real.pi / gaussB s θ) ^ (1 / 2 : ℂ)) ^ 2 = Real.pi / gaussB s θ := by
    have := Complex.cpow_nat_inv_pow ((Real.pi : ℂ) / gaussB s θ) (n := 2) (by norm_num)
    simpa using this
  rw [h3]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma integrable_sq_pdf (s : ℝ≥0) (hs : s ≠ 0) (a : ℝ) :
    Integrable (fun y : ℝ => (1 + y ^ 2) * gaussianPDFReal a s y) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal a s) := IsGaussian.memLp_id _ 2 (by simp)
  have h2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal a s) := by
    simpa using hmem.integrable_sq
  have h1 : Integrable (fun y : ℝ => 1 + y ^ 2) (gaussianReal a s) := (integrable_const _).add h2
  rw [gaussianReal_of_var_ne_zero _ hs,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF a s)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg a s y), mul_comm]

lemma integrable_pdf_mul (s : ℝ≥0) (hs : s ≠ 0) (a : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C * (1 + y ^ 2)) :
    Integrable (fun y : ℝ => (gaussianPDFReal a s y : ℂ) * f y) := by
  have hb := (integrable_sq_pdf s hs a).const_mul C
  refine Integrable.mono' hb ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y : ℝ => (gaussianPDFReal a s y : ℂ)).aestronglyMeasurable.mul hf
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianPDFReal_nonneg a s y)]
    calc gaussianPDFReal a s y * ‖f y‖ ≤ gaussianPDFReal a s y * (C * (1 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hC y) (gaussianPDFReal_nonneg a s y)
      _ = C * ((1 + y ^ 2) * gaussianPDFReal a s y) := by ring

lemma hasDerivAt_pdf (s : ℝ≥0) (hs : s ≠ 0) (a y : ℝ) :
    HasDerivAt (gaussianPDFReal a s) (-((y - a) / s) * gaussianPDFReal a s y) y := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have h1 : HasDerivAt (fun y : ℝ => -(y - a) ^ 2 / (2 * (s : ℝ)))
      (-(2 * (y - a)) / (2 * s)) y := by
    have := (((hasDerivAt_id y).sub_const a).pow 2).neg.div_const (2 * (s : ℝ))
    refine this.congr_deriv ?_
    simp only [id]
    norm_num
  have h2 := (h1.exp).const_mul ((Real.sqrt (2 * Real.pi * s))⁻¹)
  rw [gaussianPDFReal_def]
  convert h2 using 1
  beta_reduce
  field_simp

/-- Stein's lemma for the Gaussian density with a `ℂ`-valued test function. -/
lemma stein_complex (s : ℝ≥0) (hs : s ≠ 0) (a : ℝ) {H H' : ℝ → ℂ}
    (hH : ∀ y, HasDerivAt H (H' y) y)
    (h1 : Integrable fun y : ℝ => (gaussianPDFReal a s y : ℂ) * H' y)
    (h2 : Integrable fun y : ℝ => ((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * H y)
    (h3 : Integrable fun y : ℝ => (gaussianPDFReal a s y : ℂ) * H y) :
    ∫ y : ℝ, ((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * H y =
      s * ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * H' y := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hsC : (s : ℂ) ≠ 0 := by simpa using hs
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => (gaussianPDFReal a s y : ℂ))
    (u' := fun y => ((-((y - a) / s) * gaussianPDFReal a s y : ℝ) : ℂ))
    (v := H) (v' := H')
    (fun y _ => (hasDerivAt_pdf s hs a y).ofReal_comp) (fun y _ => hH y)
    (by simpa [Pi.mul_def] using h1) ?_ (by simpa [Pi.mul_def] using h3)
  · have e1 : ∀ y : ℝ, ((-((y - a) / s) * gaussianPDFReal a s y : ℝ) : ℂ) * H y =
        -(1 / (s : ℂ)) * (((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * H y) := by
      intro y; push_cast; field_simp
    simp_rw [e1, integral_const_mul] at key
    rw [key]; field_simp
  · have : (fun y : ℝ => ((-((y - a) / s) * gaussianPDFReal a s y : ℝ) : ℂ) * H y) =
        fun y => -(1 / (s : ℂ)) * (((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * H y) := by
      funext y; push_cast; field_simp
    simp only [Pi.mul_def]
    rw [this]; exact h2.const_mul _

/-- The oscillating test function `y ↦ exp(iθ y²)`. -/
noncomputable def oscF (θ : ℝ) (y : ℝ) : ℂ := cexp (θ * I * (y : ℂ) ^ 2)

lemma norm_oscF (θ y : ℝ) : ‖oscF θ y‖ = 1 := by
  unfold oscF
  have : (θ : ℂ) * I * (y : ℂ) ^ 2 = ((θ * y ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma hasDerivAt_oscF (θ y : ℝ) :
    HasDerivAt (oscF θ) (2 * θ * I * y * oscF θ y) y := by
  unfold oscF
  have h1 : HasDerivAt (fun y : ℝ => (θ : ℂ) * I * (y : ℂ) ^ 2) (θ * I * (2 * y)) y := by
    have := ((hasDerivAt_id (y : ℂ)).pow 2).const_mul ((θ : ℂ) * I)
    have h2 := this.comp_ofReal
    simpa using h2
  have := h1.cexp
  convert this using 1
  ring

lemma integrable_oscF_aux (s : ℝ≥0) (hs : s ≠ 0) (a : ℝ) (θ : ℝ) :
    Integrable (fun y : ℝ => (gaussianPDFReal a s y : ℂ) * oscF θ y) ∧
    Integrable (fun y : ℝ => ((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * oscF θ y) ∧
    Integrable (fun y : ℝ => (gaussianPDFReal a s y : ℂ) * ((y : ℂ) * oscF θ y)) ∧
    Integrable (fun y : ℝ => (gaussianPDFReal a s y : ℂ) * (2 * θ * I * y * oscF θ y)) := by
  have hF : Continuous (oscF θ) := by unfold oscF; fun_prop
  have hFm : AEStronglyMeasurable (oscF θ) volume := hF.aestronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using integrable_pdf_mul s hs a (f := oscF θ) hFm (C := 1) (fun y => by
      rw [norm_oscF]; nlinarith [sq_nonneg y])
  · have := integrable_pdf_mul s hs a (f := fun y => ((y - a : ℝ) : ℂ) * oscF θ y)
      (by unfold oscF; fun_prop) (C := 1 + |a|) (fun y => by
        rw [norm_mul, norm_oscF, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |y - a| ≤ |y| + |a| := abs_sub _ _
        have h2 : |y| ≤ 1 + y ^ 2 := by cases abs_cases y <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]
        nlinarith [abs_nonneg a, abs_nonneg y, sq_nonneg y])
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  · refine integrable_pdf_mul s hs a (f := fun y => (y : ℂ) * oscF θ y)
      (by unfold oscF; fun_prop) (C := 1) (fun y => ?_)
    rw [norm_mul, norm_oscF, mul_one, Complex.norm_real, Real.norm_eq_abs]
    cases abs_cases y <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]
  · refine integrable_pdf_mul s hs a (f := fun y => 2 * θ * I * y * oscF θ y)
      (by unfold oscF; fun_prop) (C := |θ|) (fun y => ?_)
    rw [norm_mul, norm_oscF, mul_one]
    have : ‖(2 * (θ : ℂ) * I * y)‖ = 2 * |θ| * |y| := by
      simp [norm_mul]
    rw [this]
    have h2 : 2 * |y| ≤ 1 + y ^ 2 := by cases abs_cases y <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]
    nlinarith [abs_nonneg θ, abs_nonneg y]

lemma integral_pdf_oscF (s : ℝ≥0) (hs : s ≠ 0) (θ a : ℝ) :
    ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * oscF θ y =
      gaussK s θ * cexp (θ * I * a ^ 2 / (2 * s * gaussB s θ)) := by
  rw [← integral_gaussian_cexp s hs θ a, integral_gaussianReal_eq_integral_smul hs]
  rw [← integral_add_left_eq_self (μ := volume) (fun y : ℝ => (gaussianPDFReal a s y : ℂ) * oscF θ y) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Complex.real_smul, oscF]
  have : gaussianPDFReal a s (a + z) = gaussianPDFReal 0 s z := by
    simp only [gaussianPDFReal_def]; congr 3; ring
  rw [this]
  push_cast
  rfl

/-- First moment against the oscillating test function (Stein). -/
lemma moment_one (s : ℝ≥0) (hs : s ≠ 0) (θ a : ℝ) :
    (1 - 2 * θ * I * s) * ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * ((y : ℂ) * oscF θ y) =
      a * ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * oscF θ y := by
  obtain ⟨i1, i2, i3, i4⟩ := integrable_oscF_aux s hs a θ
  have st := stein_complex s hs a (H := oscF θ) (H' := fun y => 2 * θ * I * y * oscF θ y)
    (fun y => hasDerivAt_oscF θ y) i4 i2 i1
  have e1 : ∫ y : ℝ, ((y - a : ℝ) : ℂ) * (gaussianPDFReal a s y : ℂ) * oscF θ y =
      (∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * ((y : ℂ) * oscF θ y)) -
        a * ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * oscF θ y := by
    rw [← integral_const_mul, ← integral_sub i3 (i1.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    push_cast; ring
  have e2 : ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * (2 * θ * I * y * oscF θ y) =
      (2 * θ * I) * ∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * ((y : ℂ) * oscF θ y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    ring
  rw [e1, e2] at st
  linear_combination st

/-- Second moment against the oscillating test function (Stein, centred case). -/
lemma moment_two (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) :
    (1 - 2 * θ * I * s) * ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y) =
      s * ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * oscF θ y := by
  obtain ⟨i1, i2, i3, i4⟩ := integrable_oscF_aux s hs 0 θ
  have hF : Continuous (oscF θ) := by unfold oscF; fun_prop
  have hH : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ) * oscF θ y)
      (oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
    have := h1.mul (hasDerivAt_oscF θ y)
    simp only [one_mul] at this
    exact this
  have j1 : Integrable fun y : ℝ => (gaussianPDFReal 0 s y : ℂ) *
      (oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y)) := by
    refine integrable_pdf_mul s hs 0 (f := fun y => oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y))
      (by unfold oscF; fun_prop) (C := 1 + 2 * |θ|) (fun y => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_oscF]
    have : ‖(y : ℂ) * (2 * θ * I * y * oscF θ y)‖ = 2 * |θ| * y ^ 2 := by
      simp only [norm_mul, norm_oscF, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
        Complex.norm_I]
      rw [show y ^ 2 = |y| * |y| from by rw [← sq_abs y]; ring]; ring
    rw [this]
    nlinarith [abs_nonneg θ, sq_nonneg y, mul_nonneg (abs_nonneg θ) (sq_nonneg y)]
  have j2 : Integrable fun y : ℝ => ((y - 0 : ℝ) : ℂ) * (gaussianPDFReal 0 s y : ℂ) *
      ((y : ℂ) * oscF θ y) := by
    have := integrable_pdf_mul s hs 0 (f := fun y => (y : ℂ) ^ 2 * oscF θ y)
      (by unfold oscF; fun_prop) (C := 1) (fun y => by
        rw [norm_mul, norm_oscF, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg y])
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [sub_zero]; ring
  have st := stein_complex s hs 0 (H := fun y : ℝ => (y : ℂ) * oscF θ y)
    (H' := fun y => oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y)) hH j1 j2 i3
  have e1 : ∫ y : ℝ, ((y - 0 : ℝ) : ℂ) * (gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) * oscF θ y) =
      ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [sub_zero]; ring
  have e2 : ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) *
        (oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y)) =
      (∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * oscF θ y) +
        (2 * θ * I) * ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y) := by
    have hI : Integrable (fun y : ℝ => (2 * θ * I) *
        ((gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y))) := by
      have := integrable_pdf_mul s hs 0 (f := fun y => (y : ℂ) ^ 2 * oscF θ y)
        (by unfold oscF; fun_prop) (C := 1) (fun y => by
          rw [norm_mul, norm_oscF, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg y])
      exact this.const_mul _
    calc ∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) *
          (oscF θ y + (y : ℂ) * (2 * θ * I * y * oscF θ y))
        = ∫ y : ℝ, ((gaussianPDFReal 0 s y : ℂ) * oscF θ y +
            (2 * θ * I) * ((gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          ring
      _ = _ := by rw [integral_add i1 hI, integral_const_mul]
  rw [e1, e2] at st
  linear_combination st

/-- The density of the BES(3) kernel: `q_s(a, y) = (y/a) p⁰_s(a, y)` for `a ≠ 0`, and the `χ₃` density
for `a = 0`. -/
noncomputable def besDens (s : ℝ≥0) (a y : ℝ) : ℝ :=
  if a = 0 then 2 / s * y ^ 2 * gaussianPDFReal 0 s y else y / a * killedDens s a y

lemma pdf_neg_arg (s : ℝ≥0) (a y : ℝ) : gaussianPDFReal a s (-y) = gaussianPDFReal (-a) s y := by
  simp only [gaussianPDFReal_def]; congr 3; ring

lemma oscF_neg (θ y : ℝ) : oscF θ (-y) = oscF θ y := by
  unfold oscF; push_cast; ring_nf

/-- Charge-function identity for the BES(3) density, `a > 0`. -/
lemma besQ_pos (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ y in Set.Ioi (0 : ℝ), (besDens s a y : ℂ) * oscF θ y =
      gaussK s θ ^ 3 * cexp (θ * I * a ^ 2 / (2 * s * gaussB s θ)) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsC : (s : ℂ) ≠ 0 := by simpa using hs
  set p : ℝ → ℂ := fun y => (gaussianPDFReal a s y : ℂ) * ((y : ℂ) * oscF θ y) with hp
  set p' : ℝ → ℂ := fun y => (gaussianPDFReal (-a) s y : ℂ) * ((y : ℂ) * oscF θ y) with hp'
  have ip : Integrable p := (integrable_oscF_aux s hs a θ).2.2.1
  have ip' : Integrable p' := (integrable_oscF_aux s hs (-a) θ).2.2.1
  have e1 : ∀ y : ℝ, (besDens s a y : ℂ) * oscF θ y = (1 / (a : ℂ)) * (p y - p' y) := by
    intro y
    have h0 : a ≠ 0 := ha.ne'
    simp only [besDens, if_neg h0, killedDens, hp, hp']
    have e2 : gaussianPDFReal 0 s (y - a) = gaussianPDFReal a s y := by
      simp only [gaussianPDFReal_def]; congr 3; ring
    have e3 : gaussianPDFReal 0 s (y + a) = gaussianPDFReal (-a) s y := by
      simp only [gaussianPDFReal_def]; congr 3; ring
    rw [e2, e3]; push_cast; field_simp
  have e4 : ∫ y in Set.Ioi (0 : ℝ), p' y = - ∫ y in Set.Iic (0 : ℝ), p y := by
    have h := integral_comp_neg_Ioi (0 : ℝ) p
    have h2 : ∀ y : ℝ, p (-y) = - p' y := by
      intro y
      simp only [hp, hp', pdf_neg_arg, oscF_neg]
      push_cast; ring
    simp_rw [h2, integral_neg, neg_zero] at h
    linear_combination (-1 : ℂ) * h
  have e5 : (∫ y in Set.Ioi (0 : ℝ), p y) + (∫ y in Set.Iic (0 : ℝ), p y) = ∫ y, p y := by
    have := integral_add_compl (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) ip
    simpa [Set.compl_Ioi] using this
  have e6 : ∫ y in Set.Ioi (0 : ℝ), (besDens s a y : ℂ) * oscF θ y = (1 / (a : ℂ)) * ∫ y, p y := by
    simp_rw [e1]
    rw [integral_const_mul, integral_sub ip.integrableOn ip'.integrableOn, e4, sub_neg_eq_add, e5]
  have m1 := moment_one s hs θ a
  have m2 := integral_pdf_oscF s hs θ a
  have hK := gaussK_sq s hs θ
  have hb := gaussB_ne s hs θ
  have h2sb : (2 * (s : ℂ) * gaussB s θ) = 1 - 2 * θ * I * s := by
    simp only [gaussB]; push_cast; field_simp
  rw [e6]
  have hne : (1 - 2 * (θ : ℂ) * I * s) ≠ 0 := by rw [← h2sb]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsC) hb
  have hI : ∫ y, p y = a * (∫ y : ℝ, (gaussianPDFReal a s y : ℂ) * oscF θ y) / (1 - 2 * θ * I * s) := by
    rw [eq_div_iff hne]; rw [mul_comm]; exact m1
  rw [hI, m2, ← h2sb]
  have hK3 : gaussK s θ ^ 3 = gaussK s θ * (2 * (s : ℂ) * gaussB s θ)⁻¹ := by
    rw [pow_succ, hK]; ring
  rw [hK3]
  field_simp

lemma besQ_zero (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), (besDens s 0 y : ℂ) * oscF θ y = gaussK s θ ^ 3 := by
  have hsC : (s : ℂ) ≠ 0 := by simpa using hs
  set q : ℝ → ℂ := fun y => (gaussianPDFReal 0 s y : ℂ) * ((y : ℂ) ^ 2 * oscF θ y) with hq
  have iq : Integrable q := by
    have := integrable_pdf_mul s hs 0 (f := fun y => (y : ℂ) ^ 2 * oscF θ y)
      (by unfold oscF; fun_prop) (C := 1) (fun y => by
        rw [norm_mul, norm_oscF, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg y])
    exact this
  have e1 : ∀ y : ℝ, (besDens s 0 y : ℂ) * oscF θ y = (2 / (s : ℂ)) * q y := by
    intro y; simp only [besDens, if_true, hq]; push_cast; ring
  have e2 : ∫ y in Set.Ioi (0 : ℝ), q y = ∫ y in Set.Iic (0 : ℝ), q y := by
    have h := integral_comp_neg_Ioi (0 : ℝ) q
    have h2 : ∀ y : ℝ, q (-y) = q y := by
      intro y
      simp only [hq, pdf_neg_arg, oscF_neg, neg_zero]
      push_cast; ring
    simp_rw [h2, neg_zero] at h
    exact h
  have e3 : (∫ y in Set.Ioi (0 : ℝ), q y) + (∫ y in Set.Iic (0 : ℝ), q y) = ∫ y, q y := by
    have := integral_add_compl (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) iq
    simpa [Set.compl_Ioi] using this
  have m1 := moment_two s hs θ
  have m2 := integral_pdf_oscF s hs θ 0
  have hK := gaussK_sq s hs θ
  have hb := gaussB_ne s hs θ
  have h2sb : (2 * (s : ℂ) * gaussB s θ) = 1 - 2 * θ * I * s := by
    simp only [gaussB]; push_cast; field_simp
  have hne : (1 - 2 * (θ : ℂ) * I * s) ≠ 0 := by
    rw [← h2sb]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsC) hb
  simp_rw [e1]
  rw [integral_const_mul]
  have hI : ∫ y, q y = s * (∫ y : ℝ, (gaussianPDFReal 0 s y : ℂ) * oscF θ y) / (1 - 2 * θ * I * s) := by
    rw [eq_div_iff hne, mul_comm]; exact m1
  have hT : ∫ y in Set.Ioi (0 : ℝ), q y = (1 / 2) * ∫ y, q y := by
    rw [← e3, ← e2]; ring
  rw [hT, hI, m2]
  simp only [ofReal_zero, mul_zero, zero_div, zero_pow two_ne_zero, Complex.exp_zero, mul_one]
  rw [← h2sb]
  have hK3 : gaussK s θ ^ 3 = gaussK s θ * (2 * (s : ℂ) * gaussB s θ)⁻¹ := by
    rw [pow_succ, hK]; ring
  rw [hK3]
  field_simp

lemma killedDens_nonneg (s : ℝ≥0) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) : 0 ≤ killedDens s a y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [killedDens]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [killedDens, gaussianPDFReal_def]
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  unfold killedDens
  simp only [gaussianPDFReal_def, sub_zero, sub_nonneg]
  have hc : 0 < (√(2 * Real.pi * (s : ℝ)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

lemma besDens_nonneg (s : ℝ≥0) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) : 0 ≤ besDens s a y := by
  unfold besDens
  split_ifs with h
  · have : 0 ≤ gaussianPDFReal 0 s y := gaussianPDFReal_nonneg _ _ _
    positivity
  · exact mul_nonneg (div_nonneg hy ha) (killedDens_nonneg s ha hy)

/-- The BES(3) kernel. -/
noncomputable def besKernel (s : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume.restrict (Set.Ioi (0 : ℝ))))
    fun a y => ENNReal.ofReal (besDens s a y)

lemma measurable_besDens (s : ℝ≥0) :
    Measurable fun q : ℝ × ℝ => ENNReal.ofReal (besDens s q.1 q.2) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold besDens
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
  · simp only [gaussianPDFReal_def]; fun_prop
  · simp only [killedDens, gaussianPDFReal_def]; fun_prop

instance (s : ℝ≥0) : IsSFiniteKernel (besKernel s) := by
  unfold besKernel
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

lemma besKernel_apply (s : ℝ≥0) (a : ℝ) {G : Set ℝ} (hG : MeasurableSet G) :
    besKernel s a G = ∫⁻ y in G ∩ Set.Ioi 0, ENNReal.ofReal (besDens s a y) := by
  unfold besKernel
  rw [Kernel.withDensity_apply' _ (measurable_besDens s) a G, Kernel.const_apply,
    Measure.restrict_restrict hG]

lemma besKernel_compl (s : ℝ≥0) (a : ℝ) : besKernel s a (Set.Ioi 0)ᶜ = 0 := by
  rw [besKernel_apply s a measurableSet_Ioi.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

lemma measurable_besDens_real (s : ℝ≥0) (a : ℝ) : Measurable fun y : ℝ => besDens s a y := by
  by_cases h : a = 0
  · simp only [besDens, h, if_true]; simp only [gaussianPDFReal_def]; fun_prop
  · simp only [besDens, h, if_false, killedDens, gaussianPDFReal_def]; fun_prop

lemma integrable_besDens (s : ℝ≥0) (hs : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun y : ℝ => besDens s a y) (volume.restrict (Set.Ioi 0)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  set C : ℝ := 1 / a + 2 / s with hC
  have hb : Integrable (fun y : ℝ => C * ((1 + y ^ 2) * gaussianPDFReal a s y))
      (volume.restrict (Set.Ioi 0)) :=
    ((integrable_sq_pdf s hs a).const_mul C).restrict
  refine Integrable.mono' hb (measurable_besDens_real s a).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
  have hy0 : (0 : ℝ) < y := hy
  have hnn := besDens_nonneg s ha hy0.le
  rw [Real.norm_of_nonneg hnn]
  have hpdf : 0 ≤ gaussianPDFReal a s y := gaussianPDFReal_nonneg _ _ _
  by_cases h : a = 0
  · subst h
    simp only [besDens, if_true]
    have h0 : (1 / (0 : ℝ)) = 0 := by simp
    rw [hC, h0]
    have : 0 ≤ 2 / (s : ℝ) * gaussianPDFReal 0 s y := by positivity
    nlinarith [this]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    simp only [besDens, h, if_false]
    have e : gaussianPDFReal 0 s (y - a) = gaussianPDFReal a s y := by
      simp only [gaussianPDFReal_def]; congr 3; ring
    have hg2 : 0 ≤ gaussianPDFReal 0 s (y + a) := gaussianPDFReal_nonneg _ _ _
    have hkd : killedDens s a y ≤ gaussianPDFReal a s y := by
      unfold killedDens; rw [e]; linarith
    have hkn := killedDens_nonneg s ha hy0.le
    calc y / a * killedDens s a y ≤ y / a * gaussianPDFReal a s y :=
          mul_le_mul_of_nonneg_left hkd (div_nonneg hy0.le ha)
      _ ≤ (1 / a + 2 / s) * ((1 + y ^ 2) * gaussianPDFReal a s y) := by
          have h1 : y / a ≤ (1 / a) * (1 + y ^ 2) := by
            rw [div_eq_mul_one_div y a, mul_comm y]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1)]) (by positivity)
          have h2 : 0 ≤ 2 / (s : ℝ) * ((1 + y ^ 2) * gaussianPDFReal a s y) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h1 hpdf]

lemma besKernel_univ_lt_top (s : ℝ≥0) (hs : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    besKernel s a Set.univ < ⊤ := by
  rw [besKernel_apply s a MeasurableSet.univ, Set.univ_inter]
  have := (integrable_besDens s hs ha).hasFiniteIntegral
  have h2 : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (besDens s a y) ≤
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖besDens s a y‖ₑ :=
    lintegral_mono fun y => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact lt_of_le_of_lt h2 this

lemma integral_cexp_besKernel (s : ℝ≥0) (hs : s ≠ 0) (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ y : ℝ, cexp (θ * ((y ^ 2 : ℝ) : ℂ) * I) ∂(besKernel s a) = ∫ y in Set.Ioi (0 : ℝ), (besDens s a y : ℂ) * oscF θ y := by
  unfold besKernel
  rw [Kernel.withDensity_apply _ (measurable_besDens s), Kernel.const_apply,
    integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (besDens s a y))
      (ENNReal.measurable_ofReal.comp (measurable_besDens_real s a))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [ENNReal.toReal_ofReal (besDens_nonneg s ha (le_of_lt hy)), Complex.real_smul, oscF]
  congr 2
  push_cast; ring

theorem law_sumSq (s : ℝ≥0) (hs : s ≠ 0) (v : Fin 3 → ℝ) :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 s).map (fun z : Fin 3 → ℝ => ∑ j, (v j + z j) ^ 2) =
      (besKernel s (Real.sqrt (∑ j, v j ^ 2))).map (fun y : ℝ => y ^ 2) := by
  set a := Real.sqrt (∑ j, v j ^ 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  haveI : IsFiniteMeasure (besKernel s a) := ⟨besKernel_univ_lt_top s hs ha0⟩
  have hR : Measurable fun z : Fin 3 → ℝ => ∑ j, (v j + z j) ^ 2 := by fun_prop
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hR.aemeasurable (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  rw [integral_cexp_besKernel s hs θ ha0]
  have hprod : ∀ z : Fin 3 → ℝ, cexp (θ * (∑ j, (v j + z j) ^ 2 : ℝ) * I) =
      ∏ j, cexp (θ * I * ((v j + z j : ℝ) : ℂ) ^ 2) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => gaussianReal 0 s)
    (fun j z => cexp (θ * I * ((v j + z : ℝ) : ℂ) ^ 2))]
  have hJ : ∀ j : Fin 3, ∫ z : ℝ, cexp (θ * I * ((v j + z : ℝ) : ℂ) ^ 2) ∂(gaussianReal 0 s) =
      gaussK s θ * cexp (θ * I * (v j) ^ 2 / (2 * s * gaussB s θ)) := fun j => by
    have := integral_gaussian_cexp s hs θ (v j)
    simpa using this
  simp_rw [hJ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ j, (θ : ℂ) * I * (v j : ℂ) ^ 2 / (2 * (s : ℂ) * gaussB s θ) =
      θ * I * (a : ℂ) ^ 2 / (2 * s * gaussB s θ) := by
    have h1 : ((a ^ 2 : ℝ) : ℂ) = ∑ j, ((v j : ℝ) : ℂ) ^ 2 := by
      rw [ha2]; push_cast; rfl
    rw [← Finset.sum_div, ← Finset.mul_sum, ← h1]; push_cast; rfl
  have hsum' : ∑ j, (θ : ℂ) * I * (v j : ℂ) ^ 2 / (2 * ((s : ℝ) : ℂ) * gaussB s θ) =
      θ * I * (a : ℂ) ^ 2 / (2 * ((s : ℝ) : ℂ) * gaussB s θ) := by
    simpa using hsum
  rw [hsum']
  rcases eq_or_lt_of_le ha0 with h0 | hpos
  · rw [← h0, besQ_zero s hs θ]
    simp
  · rw [besQ_pos s hs θ hpos]

/-- **The law of the norm of a shifted Gaussian vector in `ℝ³`**: it depends on the shift `v` only
through `‖v‖`, and is the BES(3) kernel. -/
theorem law_norm_add (s : ℝ≥0) (hs : s ≠ 0) (v : Fin 3 → ℝ) {G : Set ℝ} (hG : MeasurableSet G) :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 s)
        {z : Fin 3 → ℝ | Real.sqrt (∑ j, (v j + z j) ^ 2) ∈ G} =
      besKernel s (Real.sqrt (∑ j, v j ^ 2)) G := by
  set a := Real.sqrt (∑ j, v j ^ 2) with ha
  have hR : Measurable fun z : Fin 3 → ℝ => ∑ j, (v j + z j) ^ 2 := by fun_prop
  have hG' : MeasurableSet (Real.sqrt ⁻¹' G) := Real.continuous_sqrt.measurable hG
  have h1 : {z : Fin 3 → ℝ | Real.sqrt (∑ j, (v j + z j) ^ 2) ∈ G} =
      (fun z : Fin 3 → ℝ => ∑ j, (v j + z j) ^ 2) ⁻¹' (Real.sqrt ⁻¹' G) := rfl
  rw [h1, ← Measure.map_apply hR hG', law_sumSq s hs v, Measure.map_apply (by fun_prop) hG']
  have h2 : (fun y : ℝ => y ^ 2) ⁻¹' (Real.sqrt ⁻¹' G) = {y | |y| ∈ G} := by
    ext y; simp [Real.sqrt_sq_eq_abs]
  rw [h2]
  have hconull : besKernel s a (Set.Ioi 0)ᶜ = 0 := besKernel_compl s a
  have hmeas : MeasurableSet {y : ℝ | |y| ∈ G} := continuous_abs.measurable hG
  calc besKernel s a {y : ℝ | |y| ∈ G}
      = besKernel s a ({y : ℝ | |y| ∈ G} ∩ Set.Ioi 0) := (measure_inter_conull hconull).symm
    _ = besKernel s a (G ∩ Set.Ioi 0) := by
        congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi]
        constructor
        · rintro ⟨h, hy⟩
          refine ⟨?_, hy⟩
          rwa [abs_of_pos hy] at h
        · rintro ⟨h, hy⟩
          exact ⟨by rwa [abs_of_pos hy], hy⟩
    _ = besKernel s a G := measure_inter_conull hconull

end

end BipolarBusemann.Infrastructure.Brownian
