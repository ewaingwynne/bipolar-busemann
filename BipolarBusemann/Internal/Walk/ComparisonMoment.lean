module

public import BipolarBusemann.Internal.Walk.ComparisonDef

/-!
# Second moments of the free frozen walk (packet IP3, deliverable 2)

Under `W.lawN`, `E[(x + L_N)²] = x² + N σ_L²` (`integral_sq_shift_Lsum`), and `x + L_N` is square
integrable.  These give the uniform integrability of the Doob weight `(x + L_N)/(σ_L √n)`:
`E[((x + L_N)/(σ_L √n))²] = a² + N/n` with `a = x/(σ_L √n)` (`integral_sq_wgt`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

variable (W : Weights)

theorem Lsum_Lstep_eq_mul (N : ℕ) (ζ : ℕ → Step) :
    ((Lsum Lstep N ζ : ℤ) : ℝ) = W.sigmaL * ∑ i ∈ Finset.range N, normStepX W i ζ := by
  have hL := (sigmaL_pos W).ne'
  rw [sum_lsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normStepX]
  field_simp

theorem memLp_sum_normStepX (N : ℕ) :
    MemLp (fun ζ ↦ ∑ i ∈ Finset.range N, normStepX W i ζ) 2 W.lawN := by
  have h : ∀ i, MemLp (normStepX W i) 2 W.lawN := fun i => by
    have := (identDistrib_normStepXY W i).comp measurable_fst
    exact (this.memLp_iff).2 (memLp_normStepX W)
  have := memLp_finsetSum' (Finset.range N) (fun i _ => h i)
  convert this using 1
  ext ζ; simp

theorem integral_sum_normStepX (N : ℕ) :
    ∫ ζ, ∑ i ∈ Finset.range N, normStepX W i ζ ∂W.lawN = 0 := by
  have h : ∀ i, ∫ ζ, normStepX W i ζ ∂W.lawN = 0 := fun i => by
    have := (identDistrib_normStepXY W i).comp measurable_fst
    exact (this.integral_eq : ∫ ζ, normStepX W i ζ ∂W.lawN = ∫ ζ, normStepX W 0 ζ ∂W.lawN).trans
      (integral_normStepX W)
  have hi : ∀ i, Integrable (normStepX W i) W.lawN := fun i => by
    have := (identDistrib_normStepXY W i).comp measurable_fst
    exact ((this.memLp_iff).2 (memLp_normStepX W)).integrable (by norm_num)
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => h i

theorem integral_sq_sum_normStepX (N : ℕ) :
    ∫ ζ, (∑ i ∈ Finset.range N, normStepX W i ζ) ^ 2 ∂W.lawN = N := by
  have hid : ∀ i, MemLp (normStepX W i) 2 W.lawN := fun i => by
    have := (identDistrib_normStepXY W i).comp measurable_fst
    exact (this.memLp_iff).2 (memLp_normStepX W)
  have hvar : ∀ i, Var[normStepX W i; W.lawN] = 1 := fun i => by
    have := (identDistrib_normStepXY W i).comp measurable_fst
    exact (this.variance_eq : Var[normStepX W i; W.lawN] = Var[normStepX W 0; W.lawN]).trans
      (variance_normStepX W)
  have hind : ∀ i j, i ≠ j → IndepFun (normStepX W i) (normStepX W j) W.lawN := fun i j hij => by
    have := (iIndepFun_normStepXY W).indepFun hij
    exact this.comp measurable_fst measurable_fst
  have h1 := IndepFun.variance_sum (μ := W.lawN) (X := fun i => normStepX W i)
    (s := Finset.range N) (fun i _ => hid i) (fun i _ j _ hij => hind i j hij)
  have hsum : (∑ i ∈ Finset.range N, normStepX W i) =
      fun ζ ↦ ∑ i ∈ Finset.range N, normStepX W i ζ := by
    ext ζ; simp
  rw [hsum] at h1
  rw [variance_of_integral_eq_zero (memLp_sum_normStepX W N).aemeasurable
    (integral_sum_normStepX W N)] at h1
  simp only [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
  exact h1

/-- **Second moment of the shifted free walk.** `E[(x + L_N)²] = x² + N σ_L²`. -/
theorem integral_sq_shift_Lsum (x : ℝ) (N : ℕ) :
    ∫ ζ, (x + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 ∂W.lawN = x ^ 2 + N * W.sigmaL ^ 2 := by
  set S : (ℕ → Step) → ℝ := fun ζ ↦ ∑ i ∈ Finset.range N, normStepX W i ζ with hS
  have hm2 := memLp_sum_normStepX W N
  have hint1 : Integrable S W.lawN := hm2.integrable (by norm_num)
  have hint2 : Integrable (fun ζ ↦ S ζ ^ 2) W.lawN := hm2.integrable_sq
  have e : ∀ ζ, (x + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 =
      x ^ 2 + (2 * x * W.sigmaL) * S ζ + W.sigmaL ^ 2 * S ζ ^ 2 := by
    intro ζ; rw [Lsum_Lstep_eq_mul W]; ring
  simp_rw [e]
  have hi1 : Integrable (fun ζ ↦ x ^ 2 + (2 * x * W.sigmaL) * S ζ) W.lawN :=
    (integrable_const _).add (hint1.const_mul _)
  have hi2 : Integrable (fun ζ ↦ W.sigmaL ^ 2 * S ζ ^ 2) W.lawN := hint2.const_mul _
  have h0 : ∫ ζ, S ζ ∂W.lawN = 0 := integral_sum_normStepX W N
  have h2 : ∫ ζ, S ζ ^ 2 ∂W.lawN = N := integral_sq_sum_normStepX W N
  have step1 := integral_add hi1 hi2
  have step2 := integral_add (integrable_const (x ^ 2)) (hint1.const_mul (2 * x * W.sigmaL))
  rw [step1]
  rw [step2, integral_const, integral_const_mul, integral_const_mul, h0, h2]
  simp [mul_comm]

theorem integrable_sq_shift_Lsum (x : ℝ) (N : ℕ) :
    Integrable (fun ζ ↦ (x + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2) W.lawN := by
  set S : (ℕ → Step) → ℝ := fun ζ ↦ ∑ i ∈ Finset.range N, normStepX W i ζ with hS
  have hm2 := memLp_sum_normStepX W N
  have hint1 : Integrable S W.lawN := hm2.integrable (by norm_num)
  have hint2 : Integrable (fun ζ ↦ S ζ ^ 2) W.lawN := hm2.integrable_sq
  have e : ∀ ζ, (x + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 =
      x ^ 2 + (2 * x * W.sigmaL) * S ζ + W.sigmaL ^ 2 * S ζ ^ 2 := by
    intro ζ; rw [Lsum_Lstep_eq_mul W]; ring
  simp_rw [e]
  exact ((integrable_const _).add (hint1.const_mul _)).add (hint2.const_mul _)

theorem integrable_shift_Lsum (x : ℝ) (N : ℕ) :
    Integrable (fun ζ ↦ x + ((Lsum Lstep N ζ : ℤ) : ℝ)) W.lawN := by
  have hm2 := memLp_sum_normStepX W N
  have hint1 : Integrable (fun ζ ↦ ∑ i ∈ Finset.range N, normStepX W i ζ) W.lawN :=
    hm2.integrable (by norm_num)
  have : (fun ζ ↦ x + ((Lsum Lstep N ζ : ℤ) : ℝ)) =
      fun ζ ↦ x + W.sigmaL * ∑ i ∈ Finset.range N, normStepX W i ζ := by
    ext ζ; rw [Lsum_Lstep_eq_mul W]
  rw [this]
  exact (integrable_const _).add (hint1.const_mul _)

/-- **Uniform second-moment bound for the weight.**  With `a = x / (σ_L √n)`,
`E[((x + L_N)/(σ_L √n))²] = a² + N / n`. -/
theorem integral_sq_wgt {n : ℕ} (hn : 0 < n) (x : ℕ) (N : ℕ) :
    ∫ ζ, (((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ))) ^ 2 ∂W.lawN =
      ((x : ℝ) / (W.sigmaL * √(n : ℝ))) ^ 2 + (N : ℝ) / n := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have e : ∀ ζ : ℕ → Step, (((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ))) ^ 2 =
      ((x : ℝ) + ((Lsum Lstep N ζ : ℤ) : ℝ)) ^ 2 / (W.sigmaL * √(n : ℝ)) ^ 2 := fun ζ => by
    rw [div_pow]
  simp_rw [e]
  rw [integral_div, integral_sq_shift_Lsum W]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

end BipolarBusemann.Internal.Walk
