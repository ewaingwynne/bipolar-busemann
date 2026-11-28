module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.HasLaw

/-!
# Non-vacuity: a planar Gaussian vector with independent blocks of covariance `Δ_j [[1,ρ],[ρ,1]]`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- A linear combination of the coordinates of a standard Gaussian vector is Gaussian. -/
theorem hasLaw_sum_mul_stdGaussian {ι : Type} [Fintype ι] (c : ι → ℝ) :
    HasLaw (fun ω : ι → ℝ ↦ ∑ p, c p * ω p) (gaussianReal 0 (∑ p, c p ^ 2).toNNReal)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1 with hμ
  have hX : ∀ p, HasLaw (fun ω : ι → ℝ ↦ c p * ω p) (gaussianReal 0 (.mk (c p ^ 2) (sq_nonneg _)))
      μ := by
    intro p
    have h0 : HasLaw (fun ω : ι → ℝ ↦ ω p) (gaussianReal 0 1) μ :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) p).hasLaw
    simpa using gaussianReal_const_mul h0 (c p)
  have hind : iIndepFun (fun p (ω : ι → ℝ) ↦ c p * ω p) μ :=
    iIndepFun_pi (X := fun p x ↦ c p * x) (fun p ↦ by fun_prop)
  have hch := hind.charFun_map_fun_sum_eq_prod (fun p ↦ (hX p).aemeasurable)
  refine ⟨?_, ?_⟩
  · exact Finset.aemeasurable_fun_sum _ fun p _ ↦ (hX p).aemeasurable
  · refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [hch, Finset.prod_apply]
    simp_rw [(hX _).map_eq, charFun_gaussianReal]
    rw [← Complex.exp_sum]
    congr 1
    have hnn : 0 ≤ ∑ p, c p ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
    simp only [Finset.sum_sub_distrib, NNReal.coe_mk, Complex.ofReal_pow, ← Finset.sum_div,
      ← Finset.sum_mul, Complex.ofReal_zero, NNReal.coe_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [Real.coe_toNNReal _ hnn]
    push_cast
    simp [Finset.sum_div, Finset.sum_mul]

/-- **Non-vacuity of the Gaussian limit.**  For every `ρ` with `ρ² ≤ 1` and every nonnegative
`Δ : Fin k → ℝ` there is a probability space carrying a vector `G` in `(ℝ × ℝ)^k` such that every
linear functional `∑_j (g_j.1 G_j.1 + g_j.2 G_j.2)` has law `N(0, ∑_j Δ_j (g_j.1² + 2ρ g_j.1 g_j.2
+ g_j.2²))`, i.e. the hypothesis on `G` in the finite-dimensional convergence theorems is
satisfiable. -/
theorem exists_planarGaussian (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) {k : ℕ} (Δ : Fin k → ℝ)
    (hΔ : ∀ j, 0 ≤ Δ j) :
    ∃ (G : (Fin k × Fin 2 → ℝ) → Fin k → ℝ × ℝ),
      Measurable G ∧ ∀ g : Fin k → ℝ × ℝ,
        HasLaw (fun ω ↦ ∑ j : Fin k, ((g j).1 * (G ω j).1 + (g j).2 * (G ω j).2))
          (gaussianReal 0 (∑ j : Fin k, Δ j *
            ((g j).1 ^ 2 + 2 * ρ * (g j).1 * (g j).2 + (g j).2 ^ 2)).toNNReal)
          (Measure.pi fun _ : Fin k × Fin 2 ↦ gaussianReal 0 1) := by
  set s : ℝ := √(1 - ρ ^ 2) with hs
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨fun ω j ↦ (√(Δ j) * ω (j, 0), √(Δ j) * (ρ * ω (j, 0) + s * ω (j, 1))), ?_, fun g ↦ ?_⟩
  · refine measurable_pi_iff.2 fun j ↦ Measurable.prodMk ?_ ?_ <;> fun_prop
  · set c : Fin k × Fin 2 → ℝ := fun p ↦
      if p.2 = 0 then √(Δ p.1) * ((g p.1).1 + ρ * (g p.1).2) else √(Δ p.1) * s * (g p.1).2 with hc
    have := hasLaw_sum_mul_stdGaussian c
    have e1 : (fun ω : Fin k × Fin 2 → ℝ ↦ ∑ p, c p * ω p) =
        fun ω ↦ ∑ j : Fin k, ((g j).1 * (√(Δ j) * ω (j, 0)) +
          (g j).2 * (√(Δ j) * (ρ * ω (j, 0) + s * ω (j, 1)))) := by
      ext ω
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hc, Fin.sum_univ_two]
      ring
    have e2 : ∑ p, c p ^ 2 = ∑ j : Fin k, Δ j *
        ((g j).1 ^ 2 + 2 * ρ * (g j).1 * (g j).2 + (g j).2 ^ 2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq : √(Δ j) ^ 2 = Δ j := Real.sq_sqrt (hΔ j)
      simp [hc, Fin.sum_univ_two, mul_pow, hq, hs2]
      ring_nf
    rw [e1, e2] at this
    exact this

end BipolarBusemann.Infrastructure.Walk.Donsker
