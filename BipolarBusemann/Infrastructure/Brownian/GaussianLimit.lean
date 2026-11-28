module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/GaussianLimit.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Gaussian limits and finite-dimensional laws of Brownian motion

Source-independent Gaussian lemmas used for the Lévy–Ciesielski construction.

* `hasLaw_sum_mul_gaussian`: a finite linear combination `∑_{j∈S} c_j ζ_j` of independent standard
  Gaussians is `N(0, ∑ c_j²)`.
* `hasLaw_of_ae_tendsto`: an a.s. limit of centered Gaussians `N(0, v_m)` with `v_m → σ` is `N(0, σ)`
  (characteristic functions and dominated convergence).
* `hasLaw_projectiveFamily_of_covariance`: for a *fixed* finite set `I` of times, a family with
  jointly Gaussian restriction to `I`, mean zero and covariance `min s t` on `I` has law
  `BrownianReal.projectiveFamily I`.  (This is Mathlib's `isPreBrownianReal_of_covariance`
  with hypotheses localised to `I`, needed because the Lévy–Ciesielski process is only Brownian
  on `[0,1]`.)
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Finset
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite linear combination of independent standard Gaussians is centered Gaussian with
variance the sum of squared coefficients. -/
theorem hasLaw_sum_mul_gaussian [IsProbabilityMeasure P] {κ : Type*} {ζ : κ → Ω → ℝ} (hmeas : ∀ j, Measurable (ζ j))
    (hind : iIndepFun ζ P) (hlaw : ∀ j, HasLaw (ζ j) (gaussianReal 0 1) P) (c : κ → ℝ)
    (S : Finset κ) :
    HasLaw (fun ω => ∑ j ∈ S, c j * ζ j ω) (gaussianReal 0 (∑ j ∈ S, c j ^ 2).toNNReal) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    exact ⟨by fun_prop, by simp⟩
  | insert i s hi ih =>
    have h1 : HasLaw (fun ω => c i * ζ i ω) (gaussianReal (c i * 0) (.mk (c i ^ 2) (sq_nonneg _) * 1)) P :=
      gaussianReal_const_mul (hlaw i) (c i)
    have hind' : iIndepFun (fun j ω => c j * ζ j ω) P :=
      hind.comp (fun j x => c j * x) (fun j => by fun_prop)
    have hI : IndepFun (∑ j ∈ s, fun ω => c j * ζ j ω) (fun ω => c i * ζ i ω) P :=
      hind'.indepFun_finsetSum_of_notMem (fun j => by have := hmeas j; fun_prop) hi
    have hI' : IndepFun (fun ω => ∑ j ∈ s, c j * ζ j ω) (fun ω => c i * ζ i ω) P := by
      convert hI using 1
      ext ω; simp
    have h2 := gaussianReal_add_gaussianReal_of_indepFun hI' ih h1
    refine ⟨by have := hmeas i; fun_prop, ?_⟩
    have e : (fun ω => ∑ j ∈ insert i s, c j * ζ j ω) =
        (fun ω => ∑ j ∈ s, c j * ζ j ω) + (fun ω => c i * ζ i ω) := by
      ext ω; simp [Finset.sum_insert hi, add_comm]
    rw [e, h2]
    congr 1
    · simp
    · rw [Finset.sum_insert hi]
      apply NNReal.eq
      have h0 : 0 ≤ ∑ j ∈ s, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [NNReal.coe_add, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ (add_nonneg (sq_nonneg _) h0)]
      simp [add_comm]

/-- A.s. limits of centered Gaussians with converging variances are centered Gaussian. -/
theorem hasLaw_of_ae_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℕ → ℝ≥0} {σ : ℝ≥0}
    (hY : ∀ m, HasLaw (Y m) (gaussianReal 0 (v m)) P) (hv : Tendsto v atTop (𝓝 σ))
    (hZ : AEMeasurable Z P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun m => Y m ω) atTop (𝓝 (Z ω))) :
    HasLaw Z (gaussianReal 0 σ) P := by
  refine ⟨hZ, ?_⟩
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianReal]
  have hc : ∀ m, charFun (P.map (Y m)) t = Complex.exp (t * 0 * Complex.I - (v m) * t ^ 2 / 2) := by
    intro m; rw [(hY m).map_eq, charFun_gaussianReal]; simp
  have hlimit : Tendsto (fun m => charFun (P.map (Y m)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
    have hm : ∀ m, AEMeasurable (Y m) P := fun m => (hY m).aemeasurable
    have hmeasf : ∀ (f : Ω → ℝ), AEMeasurable f P →
        charFun (P.map f) t = ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := by
      intro f hf
      rw [charFun_apply_real, integral_map hf]
      exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I)).aestronglyMeasurable
    simp_rw [hmeasf _ hZ, hmeasf _ (hm _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
    · intro m
      exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I)).comp_aestronglyMeasurable (hm m).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Complex.norm_exp]; simp
    · filter_upwards [hlim] with ω hω
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp hω).const_mul _ |>.mul_const _)
  have hlimit2 : Tendsto (fun m => charFun (P.map (Y m)) t) atTop
      (𝓝 (Complex.exp (t * 0 * Complex.I - σ * t ^ 2 / 2))) := by
    simp_rw [hc]
    refine ((Complex.continuous_exp.tendsto _).comp ?_)
    refine Tendsto.sub tendsto_const_nhds ?_
    refine Tendsto.div_const (Tendsto.mul_const _ ?_) _
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((NNReal.continuous_coe.tendsto σ).comp hv)
  simpa using tendsto_nhds_unique hlimit hlimit2

theorem hasLaw_projectiveFamily_of_covariance {X : ℝ≥0 → Ω → ℝ} (I : Finset ℝ≥0)
    (hm : ∀ t, Measurable (X t)) (hG : HasGaussianLaw (fun ω ↦ I.restrict (X · ω)) P)
    (h2 : ∀ t ∈ I, P[X t] = 0) (h3 : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → cov[X s, X t; P] = s) :
    HasLaw (fun ω ↦ I.restrict (X · ω)) (projectiveFamily I) P := by
  refine ⟨.of_eval fun _ ↦ (hm _).aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := hG.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_id_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      simp only [PiLp.continuousLinearEquiv_symm_apply, integral_id_projectiveFamily,
        WithLp.toLp_zero, WithLp.toLp_eq_zero]
      congr with i
      rw [eval_integral]
      · simpa using h2 _ i.2
      · exact fun _ ↦ (hG.eval _).integrable
    any_goals fun_prop
    exact .of_eval fun _ ↦ (hm _).aemeasurable
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_eval_projectiveFamily, covariance_map]
      · wlog hij : i.1 ≤ j.1 generalizing i j
        · rw [covariance_comm, this j i (by grind), min_comm]
        rw [min_eq_left hij]
        exact h3 i i.2 j j.2 hij
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      exact .of_eval (fun _ ↦ (hm _).aemeasurable)
    · exact fun i ↦ (IsGaussian.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((hG).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

end

end BipolarBusemann.Infrastructure.Brownian
