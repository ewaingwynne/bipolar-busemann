module

public import BipolarBusemann.Infrastructure.Brownian.WienerProduct
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A planar continuous process with correlation-`ρ` Gaussian increments (non-vacuity)

Packet IP2, Part A corollary.  On `(Wiener4, w4Measure)`, `Z = (B⁰, ρ B⁰ + √(1-ρ²) B¹)` (`w4Planar`) has
continuous paths, `Z 0 = 0`, and every linear functional of its increments along a monotone time sequence is
centred Gaussian with covariance `Δ [[1,ρ],[ρ,1]]` (`w4Planar_hasLaw`, `exists_planar_process`).  This is
the non-vacuity of the hypothesis `hZ` of the planar Donsker theorem (IP1c).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- Gaussian law of a weighted sum of the increments of a Brownian motion along a monotone
sequence of times. -/
lemma hasLaw_sum_incr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) {t : ℕ → ℝ≥0}
    (ht : Monotone t) (k : ℕ) (a : Fin k → ℝ) :
    HasLaw (fun ω => ∑ j : Fin k, a j * (B (t ((j : ℕ) + 1)) ω - B (t (j : ℕ)) ω))
      (gaussianReal 0 (∑ j : Fin k, Real.toNNReal (a j ^ 2 *
        (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ))))) P := by
  have hind : iIndepFun (fun (j : Fin k) ω => B (t ((j : ℕ) + 1)) ω - B (t (j : ℕ)) ω) P :=
    (hB.toIsPreBrownianReal.hasIndepIncrements.nat ht).precomp (g := fun j : Fin k => (j : ℕ))
      Fin.val_injective
  have hind' : iIndepFun (fun (j : Fin k) ω => a j * (B (t ((j : ℕ) + 1)) ω - B (t (j : ℕ)) ω)) P :=
    hind.comp (fun j x => a j * x) (fun j => by fun_prop)
  have hlaw : ∀ j : Fin k, HasLaw (fun ω => a j * (B (t ((j : ℕ) + 1)) ω - B (t (j : ℕ)) ω))
      (gaussianReal 0 (Real.toNNReal (a j ^ 2 *
        (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ))))) P := by
    intro j
    have hle : t (j : ℕ) ≤ t ((j : ℕ) + 1) := ht (Nat.le_succ _)
    have h : HasLaw (B (t ((j : ℕ) + 1)) - B (t (j : ℕ)))
        (gaussianReal 0 (t ((j : ℕ) + 1) - t (j : ℕ))) P := by
      have := hB.hasLaw_sub (t ((j : ℕ) + 1)) (t (j : ℕ))
      convert this using 2
      apply NNReal.eq
      rw [NNReal.coe_sub hle]
      simp only [coe_nndist, Real.dist_eq]
      exact (abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hle))).symm
    have h2 := gaussianReal_const_mul (by simpa using h) (a j)
    convert h2 using 2
    · simp
    · apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _)
        (sub_nonneg.2 (NNReal.coe_le_coe.2 hle)))]
      rfl
  have := hasLaw_sum_indep (fun j => ((hm _).sub (hm _)).const_mul (a j)) hind' hlaw Finset.univ
  exact this

/-- The planar process `(B⁰, ρ B⁰ + √(1-ρ²) B¹)` built from two of the four independent Brownian motions. -/
noncomputable def w4Planar (ρ : ℝ) (t : ℝ≥0) (ω : Wiener4) : ℝ × ℝ :=
  (w4B 0 t ω, ρ * w4B 0 t ω + Real.sqrt (1 - ρ ^ 2) * w4B 1 t ω)

/-- **Non-vacuity of the Gaussian limit hypothesis `hZ` of the planar Donsker theorem**: for `ρ² ≤ 1`
the planar process `Z = (B⁰, ρ B⁰ + √(1-ρ²) B¹)` on `(Wiener4, w4Measure)` has continuous paths,
`Z 0 = 0`, and all increment linear functionals are centred Gaussian with covariance
`Δ [[1,ρ],[ρ,1]]`. -/
theorem w4Planar_hasLaw (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) {t : ℕ → ℝ≥0} (ht : Monotone t) (k : ℕ)
    (g : Fin k → ℝ × ℝ) :
    HasLaw (fun ω => ∑ j : Fin k, ((g j).1 * (w4Planar ρ (t ((j : ℕ) + 1)) ω - w4Planar ρ (t (j : ℕ)) ω).1 +
        (g j).2 * (w4Planar ρ (t ((j : ℕ) + 1)) ω - w4Planar ρ (t (j : ℕ)) ω).2))
      (gaussianReal 0 (∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
        ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * ρ)).toNNReal)
      w4Measure := by
  set c : ℝ := Real.sqrt (1 - ρ ^ 2) with hc
  have hc2 : c ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  set a : Fin k → ℝ := fun j => (g j).1 + ρ * (g j).2 with ha
  set b : Fin k → ℝ := fun j => c * (g j).2 with hb
  have h0 := hasLaw_sum_incr (isBrownianReal_w4B 0) (measurable_w4B 0) ht k a
  have h1 := hasLaw_sum_incr (isBrownianReal_w4B 1) (measurable_w4B 1) ht k b
  have hI : IndepFun (fun ω => ∑ j : Fin k, a j * (w4B 0 (t ((j : ℕ) + 1)) ω - w4B 0 (t (j : ℕ)) ω))
      (fun ω => ∑ j : Fin k, b j * (w4B 1 (t ((j : ℕ) + 1)) ω - w4B 1 (t (j : ℕ)) ω)) w4Measure := by
    have h := iIndepFun_w4B.indepFun (show (0 : Fin 4) ≠ 1 by decide)
    exact h.comp (φ := fun p : ℝ≥0 → ℝ => ∑ j : Fin k, a j * (p (t ((j : ℕ) + 1)) - p (t (j : ℕ))))
      (ψ := fun p : ℝ≥0 → ℝ => ∑ j : Fin k, b j * (p (t ((j : ℕ) + 1)) - p (t (j : ℕ))))
      (by fun_prop) (by fun_prop)
  have h2 := gaussianReal_add_gaussianReal_of_indepFun hI h0 h1
  have e1 : (fun ω => ∑ j : Fin k, ((g j).1 * (w4Planar ρ (t ((j : ℕ) + 1)) ω - w4Planar ρ (t (j : ℕ)) ω).1 +
        (g j).2 * (w4Planar ρ (t ((j : ℕ) + 1)) ω - w4Planar ρ (t (j : ℕ)) ω).2)) =
      (fun ω => ∑ j : Fin k, a j * (w4B 0 (t ((j : ℕ) + 1)) ω - w4B 0 (t (j : ℕ)) ω)) +
        (fun ω => ∑ j : Fin k, b j * (w4B 1 (t ((j : ℕ) + 1)) ω - w4B 1 (t (j : ℕ)) ω)) := by
    funext ω
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, w4Planar, Prod.fst_sub, Prod.snd_sub, ha, hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmeas : AEMeasurable (fun ω => ∑ j : Fin k, ((g j).1 * (w4Planar ρ (t ((j : ℕ) + 1)) ω -
        w4Planar ρ (t (j : ℕ)) ω).1 + (g j).2 * (w4Planar ρ (t ((j : ℕ) + 1)) ω -
        w4Planar ρ (t (j : ℕ)) ω).2)) w4Measure := by
    rw [e1]
    exact (h0.aemeasurable.add h1.aemeasurable)
  refine ⟨hmeas, ?_⟩
  rw [e1, h2, add_zero]
  congr 1
  have hΔ : ∀ j : Fin k, 0 ≤ (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) := fun j =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ht (Nat.le_succ _)))
  have hnn : ∀ j : Fin k, 0 ≤ (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
      ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * ρ) := by
    intro j
    refine mul_nonneg (hΔ j) ?_
    nlinarith [sq_nonneg ((g j).1 + ρ * (g j).2), sq_nonneg (g j).2, mul_nonneg (sq_nonneg (g j).2)
      (sub_nonneg.2 hρ)]
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_sum,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => hnn j)]
  simp only [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hΔ _))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ha, hb]
  have hc2' := hc2
  linear_combination (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) * (g j).2 ^ 2 * hc2'

lemma continuous_w4Planar (ρ : ℝ) (ω : Wiener4) : Continuous (w4Planar ρ · ω) := by
  unfold w4Planar
  exact (continuous_w4B 0 ω).prodMk (((continuous_w4B 0 ω).const_mul ρ).add
    ((continuous_w4B 1 ω).const_mul _))

lemma w4Planar_zero (ρ : ℝ) (ω : Wiener4) : w4Planar ρ 0 ω = 0 := by
  simp [w4Planar, w4B_zero]

lemma measurable_w4Planar (ρ : ℝ) (t : ℝ≥0) : Measurable (w4Planar ρ t) := by
  unfold w4Planar
  exact (measurable_w4B 0 t).prodMk (((measurable_w4B 0 t).const_mul ρ).add
    ((measurable_w4B 1 t).const_mul _))

/-- **Existence of a planar continuous process with correlation-`ρ` Gaussian finite-dimensional
laws** (the non-vacuity of the hypothesis `hZ` of the planar Donsker theorem). -/
theorem exists_planar_process (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ),
      IsProbabilityMeasure P ∧ (∀ ω, Continuous (Z · ω)) ∧ (∀ ω, Z 0 ω = 0) ∧
      (∀ t, Measurable (Z t)) ∧
      ∀ {t : ℕ → ℝ≥0}, Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ),
        HasLaw (fun ω => ∑ j : Fin k, ((g j).1 * (Z (t ((j : ℕ) + 1)) ω - Z (t (j : ℕ)) ω).1 +
            (g j).2 * (Z (t ((j : ℕ) + 1)) ω - Z (t (j : ℕ)) ω).2))
          (gaussianReal 0 (∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
            ((g j).1 ^ 2 * 1 + (g j).2 ^ 2 * 1 + 2 * (g j).1 * (g j).2 * ρ)).toNNReal) P :=
  ⟨Wiener4, inferInstance, w4Measure, w4Planar ρ, inferInstance, continuous_w4Planar ρ,
    w4Planar_zero ρ, measurable_w4Planar ρ, fun ht k g => w4Planar_hasLaw ρ hρ ht k g⟩

end

end BipolarBusemann.Infrastructure.Brownian
