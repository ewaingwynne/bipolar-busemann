module

public import BipolarBusemann.Infrastructure.Brownian.OrthogonalBes
public import BipolarBusemann.Frozen.Diffusive.conditionedLimitPath
import Mathlib.Probability.Independence.Basic

/-!
# `conditionedLimitPath` as the BES(3) / orthogonal-Brownian process (packet IP2, step V2)

* `conditionedLimitPath_eq`: the frozen `conditionedLimitPath ρ B ω t` is
  `(A_t, ρ A_t + √(1-ρ²) B³_t)` where `A = besProcess (B⁰,B¹,B²) 0` is the BES(3) process from `0`;
* `conditionedLimitPath_fdd`: its finite-dimensional laws are the iterated BES(3) kernels from the
  entrance point `0` (the `χ₃` law), integrated against the Gaussian law of `(B³_{tᵢ})ᵢ`.

Together with `orthogonal_doob_fdd` (the Doob transform of killed Brownian motion with an orthogonal
independent coordinate, `x > 0`) and the Feller continuity `iterInt_besKernel_continuousOn` of the kernels
in the starting point `x ∈ [0, ∞)`, this is the identification step V5 of the route to Lemma 3.11.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal
open BipolarBusemann.Infrastructure.Brownian
namespace BipolarBusemann.Internal.Walk

@[expose] public section

/-- The frozen `conditionedLimitPath` is `(A, ρ A + √(1-ρ²) B³)` with `A = ‖(B⁰,B¹,B²)‖`, the BES(3)
process `besProcess _ 0` of the Brownian triple `B⁰,B¹,B²`. -/
theorem conditionedLimitPath_eq {Ω : Type*} (ρ : ℝ) (B : Fin 4 → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    conditionedLimitPath ρ B ω t =
      (besProcess (fun j => B j.castSucc) 0 t ω,
        ρ * besProcess (fun j => B j.castSucc) 0 t ω + Real.sqrt (1 - ρ ^ 2) * B 3 t ω) := by
  have h : besProcess (fun j => B j.castSucc) 0 t ω =
      Real.sqrt (B 0 t ω ^ 2 + B 1 t ω ^ 2 + B 2 t ω ^ 2) := by
    unfold besProcess axisVec
    rw [Fin.sum_univ_three]
    simp
  rw [h]
  rfl

/-- **Finite-dimensional laws of `conditionedLimitPath` (B4/B5, entrance form).**  For four independent
Brownian motions `B⁰,…,B³`, the fdd of `t ↦ (A_t, ρ A_t + √(1-ρ²) B³_t)` from `0` are obtained by
integrating the iterated BES(3) kernels from the entrance point `0` (`besKernel s 0` is the `χ₃` law)
against the Gaussian law of `(B³_{tᵢ})ᵢ`, and the orthogonal coordinate enters only through the shift
`v`. -/
theorem conditionedLimitPath_fdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : Fin 4 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P)
    (hind : iIndepFun (fun j ω t => B j t ω) P) (hm : ∀ j t, Measurable (B j t)) (ρ : ℝ) (k : ℕ)
    (t : Fin k → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    (Φ : (Fin k → ℝ × ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun i => conditionedLimitPath ρ B ω (t i)) ∂P =
      ∫⁻ v, iterInt besKernel 0 k t (fun u => Φ (fun i => (u i,
        ρ * u i + Real.sqrt (1 - ρ ^ 2) * v i))) ∂(P.map fun ω i => B 3 (t i) ω) := by
  classical
  set W : Fin 3 → ℝ≥0 → Ω → ℝ := fun j => B j.castSucc with hW
  set c : ℝ := Real.sqrt (1 - ρ ^ 2) with hc
  set Ψ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ≥0∞ := fun u v =>
    Φ (fun i => (u i, ρ * u i + c * v i)) with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) := by
    refine hΦ.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  set A : Ω → Fin k → ℝ := fun ω i => besProcess W 0 (t i) ω with hA
  set V : Ω → Fin k → ℝ := fun ω i => B 3 (t i) ω with hV
  have hAm : Measurable A := measurable_pi_iff.2 fun i => by
    show Measurable fun ω => Real.sqrt (∑ j : Fin 3, (axisVec 0 j + W j (t i) ω) ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ =>
      (((hm _ _).const_add _).pow_const 2))
  have hVm : Measurable V := measurable_pi_iff.2 fun i => hm _ _
  have hind3 : iIndepFun (fun j ω t => W j t ω) P :=
    hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective 3)
  have hind4 : IndepFun (fun ω j t => W j t ω) (fun ω t => B 3 t ω) P := by
    have h := hind.indepFun_finset (Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4)) {3}
      (by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j
        fin_cases j <;> decide)
      (fun j => (measurable_pi_iff.2 fun t => hm j t))
    have hφ : Measurable fun (p : (i : Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4)) → ℝ≥0 → ℝ) =>
        fun (j : Fin 3) => p ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    have hψ : Measurable fun (p : (i : ({3} : Finset (Fin 4))) → ℝ≥0 → ℝ) => p ⟨3, Finset.mem_singleton_self _⟩ :=
      measurable_pi_apply _
    exact h.comp hφ hψ
  have hindA : IndepFun (fun ω => (A ω, (1 : ℝ≥0∞))) V P := by
    have hφ : Measurable fun (p : Fin 3 → ℝ≥0 → ℝ) =>
        ((fun i : Fin k => Real.sqrt (∑ j : Fin 3, (axisVec 0 j + p j (t i)) ^ 2)), (1 : ℝ≥0∞)) := by
      refine Measurable.prodMk ?_ measurable_const
      refine measurable_pi_iff.2 fun i => ?_
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ => by fun_prop)
    have hψ : Measurable fun (q : ℝ≥0 → ℝ) (i : Fin k) => q (t i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (t i)
    exact hind4.comp hφ hψ
  have key := lintegral_indep_comp (P := P) hAm measurable_const hVm hindA hΨm
  have hL : ∫⁻ ω, Φ (fun i => conditionedLimitPath ρ B ω (t i)) ∂P =
      ∫⁻ ω, (fun _ => (1 : ℝ≥0∞)) ω * Ψ (A ω) (V ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [one_mul, hΨ, hA, hV]
    congr 1
    funext i
    rw [conditionedLimitPath_eq]
  rw [hL, key]
  refine lintegral_congr fun v => ?_
  have hGm : Measurable fun u : Fin k → ℝ => Ψ u v := hΨm.comp (measurable_id.prodMk measurable_const)
  have := besProcess_fdd (P := P) (fun j => hB j.castSucc) hind3 (fun j s => hm _ _) (x := 0) le_rfl k t ht ht0
    (fun u => Ψ u v) hGm
  simpa [hA, hW] using this

end

end BipolarBusemann.Internal.Walk
