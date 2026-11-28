module

public import BipolarBusemann.Internal.Walk.ComparisonMoment
public import BipolarBusemann.Infrastructure.Walk.Cond.DensCompare

/-!
# `L¹` linearisation of the `h`-weight (packet IP3, deliverables 2 and 3)

Under the free law `W.lawN`, the `h`-weight `densR` of `P̂ₓ` is, in `L¹`, the linear weight
`1{alive} · (x + L_N)/x`:

`∫ |densR - 1{alive} (x + L_N)/x| dμ ≤ (1/c) ((2ε + K/x)(1 + N σ_L²/(2x²)) + K/x)`

whenever `|U m - c m| ≤ ε m + K` (`l1_densR_sub_alive`).  The bound is the combination of the renewal
asymptotics `U(m)/m → c_U` (F5(e)) and the second moment `E (x + L_N)² = x² + N σ_L²`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

/-- The linear weight `1{x + L_j ≥ 0, j ≤ N} · (x + L_N)/x`. -/
def linWeight (x N : ℕ) (ζ : ℕ → Step) : ℝ :=
  if ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ζ then ((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) / x else 0

theorem measurable_linWeight (x N : ℕ) : Measurable (linWeight x N) := by
  unfold linWeight
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {ω : ℕ → Step | ∀ j ≤ N, 0 ≤ (x : ℤ) + Lsum Lstep j ω} =
        ⋂ j ∈ Finset.range (N + 1), {ω | 0 ≤ (x : ℤ) + Lsum Lstep j ω} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_le measurable_const (measurable_const.add (measurable_Lsum Lstep j))
  · have : Measurable fun ω : ℕ → Step => ((Lsum Lstep N ω : ℤ) : ℝ) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_Lsum Lstep N)
    exact (measurable_const.add this).div_const _

/-- **`L¹` comparison of the `h`-weight with its linearisation.** -/
theorem l1_densR_sub_alive {ε K : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ m : ℕ, |renewalU (W.nu.map Lstep) m - renewalConst (W.nu.map Lstep) * m| ≤ ε * m + K)
    {x : ℕ} (hx : 1 ≤ x) (N : ℕ) :
    Integrable (fun ζ ↦ densR W.nu Lstep x N ζ - linWeight x N ζ) W.lawN ∧
    ∫ ζ, |densR W.nu Lstep x N ζ - linWeight x N ζ| ∂W.lawN ≤
      (1 / renewalConst (W.nu.map Lstep)) *
        ((2 * ε + K / x) * (1 + N * W.sigmaL ^ 2 / (2 * (x : ℝ) ^ 2)) + K / x) := by
  set c := renewalConst (W.nu.map Lstep) with hc
  have hc0 : 0 < c := renewalConst_pos
  have hK0 : 0 ≤ K := by
    have := hK 0
    simp [renewalU_zero] at this
    linarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  set a : ℝ := 2 * ε / x + K / (x : ℝ) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set h : (ℕ → Step) → ℝ := fun ζ ↦
    (1 / c) * (a * (((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 / (2 * x) + x / 2) + K / x) with hh
  have hpt : ∀ ζ, |densR W.nu Lstep x N ζ - linWeight x N ζ| ≤ h ζ := by
    intro ζ
    have h1 := abs_densR_sub_le (q := W.nu) (lstep := Lstep) hε hK hx N ζ
    refine h1.trans ?_
    set M : ℝ := (x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ) with hM
    have hMx : max M 0 ≤ M ^ 2 / (2 * x) + x / 2 := by
      refine max_le ?_ (by positivity)
      have : 0 ≤ (M - x) ^ 2 := sq_nonneg _
      have e : M ^ 2 / (2 * x) + x / 2 - M = (M - x) ^ 2 / (2 * x) := by field_simp; ring
      have : 0 ≤ (M - x) ^ 2 / (2 * x) := by positivity
      linarith
    have e2 : 2 * ε * max M 0 / x + K / x + K * max M 0 / x ^ 2 = a * max M 0 + K / x := by
      rw [ha]; field_simp; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hMx ha0
    linarith
  have hint2 := integrable_sq_shift_Lsum W (x : ℝ) N
  have hG : Integrable (fun ζ : ℕ → Step ↦
      ((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 / (2 * x) + (x : ℝ) / 2) W.lawN :=
    (hint2.div_const (2 * (x : ℝ))).add (integrable_const ((x : ℝ) / 2))
  have hint : Integrable h W.lawN :=
    (((hG.const_mul a).add (integrable_const (K / (x : ℝ)))).const_mul (1 / c))
  have hmeas : Measurable fun ζ ↦ |densR W.nu Lstep x N ζ - linWeight x N ζ| :=
    continuous_abs.measurable.comp ((measurable_densR x N).sub (measurable_linWeight x N))
  have hI : Integrable (fun ζ ↦ densR W.nu Lstep x N ζ - linWeight x N ζ) W.lawN :=
    hint.mono' ((measurable_densR x N).sub (measurable_linWeight x N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hpt ζ)
  refine ⟨hI, ?_⟩
  have hle : ∫ ζ, |densR W.nu Lstep x N ζ - linWeight x N ζ| ∂W.lawN ≤ ∫ ζ, h ζ ∂W.lawN :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ ↦ abs_nonneg _) hint
      (Filter.Eventually.of_forall hpt)
  refine hle.trans (le_of_eq ?_)
  have e1 : ∫ ζ, (((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 / (2 * x) + (x : ℝ) / 2) ∂W.lawN =
      ((x : ℝ) ^ 2 + N * W.sigmaL ^ 2) / (2 * x) + x / 2 := by
    rw [integral_add (hint2.div_const (2 * (x : ℝ))) (integrable_const _), integral_div,
      integral_sq_shift_Lsum W]
    simp
  have hI : ∫ ζ, h ζ ∂W.lawN = (1 / c) * (a * (((x : ℝ) ^ 2 + N * W.sigmaL ^ 2) / (2 * x) + x / 2)
      + K / x) := by
    simp only [hh]
    rw [integral_const_mul, integral_add (hG.const_mul a) (integrable_const _),
      integral_const_mul, e1]
    simp
  rw [hI]
  congr 1
  rw [ha]
  field_simp
  ring

end BipolarBusemann.Internal.Walk
