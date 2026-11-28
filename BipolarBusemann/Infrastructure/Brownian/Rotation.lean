module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/Rotation.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Rotation invariance of planar Brownian motion

If `X, Y` are independent Brownian motions then `(X + Y)/√2` and `(X - Y)/√2` are independent
Brownian motions (`isBrownianReal_rotate`).  The proof goes through the joint Gaussian process
`Sum.elim X Y` on `ℝ≥0 ⊕ ℝ≥0` (independent Gaussian processes are jointly Gaussian), the covariance
computation, and Mathlib's `IsGaussianProcess.indepFun_of_covariance_eq_zero`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}

/-- Two independent Gaussian processes form a jointly Gaussian process on the disjoint union of
the index sets. -/
lemma isGaussianProcess_sumElim_of_indepFun (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P) (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) :
    IsGaussianProcess (Sum.elim X Y) P where
  hasGaussianLaw I := by
    classical
    set IL : Finset ℝ≥0 := I.toLeft
    set IR : Finset ℝ≥0 := I.toRight
    have hind : IndepFun (fun ω => IL.restrict (X · ω)) (fun ω => IR.restrict (Y · ω)) P :=
      hXY.comp (φ := fun f : ℝ≥0 → ℝ => IL.restrict f) (ψ := fun f : ℝ≥0 → ℝ => IR.restrict f)
        (by fun_prop) (by fun_prop)
    have hpair := IndepFun.hasGaussianLaw (hX.hasGaussianLaw IL) (hY.hasGaussianLaw IR) hind
    let L : ((IL → ℝ) × (IR → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun x i := match i with
          | ⟨Sum.inl s, hs⟩ => x.1 ⟨s, by simpa [IL] using hs⟩
          | ⟨Sum.inr t, ht⟩ => x.2 ⟨t, by simpa [IR] using ht⟩
        map_add' x y := by
          ext ⟨i, hi⟩; cases i <;> simp
        map_smul' c x := by
          ext ⟨i, hi⟩; cases i <;> simp
        cont := by
          refine continuous_pi fun ⟨i, hi⟩ => ?_
          cases i
          · exact (continuous_apply _).comp continuous_fst
          · exact (continuous_apply _).comp continuous_snd }
    have := hpair.map L
    convert this using 1
    ext ω ⟨i, hi⟩
    cases i <;> rfl


lemma memLp_two_of_isBrownianReal (hX : IsBrownianReal X P) (t : ℝ≥0) : MemLp (X t) 2 P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private lemma cov_rot (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) (a b c d : ℝ) (s t : ℝ≥0) :
    cov[fun ω => a * X s ω + b * Y s ω, fun ω => c * X t ω + d * Y t ω; P] =
      a * c * min s t + b * d * min s t := by
  have hmX := memLp_two_of_isBrownianReal hX
  have hmY := memLp_two_of_isBrownianReal hY
  have h0 : ∀ s t, cov[X s, Y t; P] = 0 := fun s t =>
    (hXY.comp (φ := fun f : ℝ≥0 → ℝ => f s) (ψ := fun f : ℝ≥0 → ℝ => f t)
      (by fun_prop) (by fun_prop)).covariance_eq_zero (hmX s) (hmY t)
  have h0' : ∀ s t, cov[Y s, X t; P] = 0 := fun s t => by rw [covariance_comm]; exact h0 t s
  have e1 : (fun ω => a * X s ω + b * Y s ω) = (fun ω => a * X s ω) + (fun ω => b * Y s ω) := rfl
  have e2 : (fun ω => c * X t ω + d * Y t ω) = (fun ω => c * X t ω) + (fun ω => d * Y t ω) := rfl
  have := hX.isGaussianProcess.isProbabilityMeasure
  have mXs := (hmX s).const_mul a
  have mYs := (hmY s).const_mul b
  have mXt := (hmX t).const_mul c
  have mYt := (hmY t).const_mul d
  rw [e1, e2, covariance_add_left mXs mYs (mXt.add mYt),
    covariance_add_right mXs mXt mYt, covariance_add_right mYs mXt mYt]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [hX.covariance_fun_eval, hY.covariance_fun_eval, h0, h0']
  simp
  ring

/-- The rotated pair `((X + Y)/√2, (X - Y)/√2)` is a Gaussian process on `ℝ≥0 ⊕ ℝ≥0`. -/
private lemma isGaussianProcess_rotate (hZ : IsGaussianProcess (Sum.elim X Y) P) :
    IsGaussianProcess (Sum.elim (fun t ω => (X t ω + Y t ω) / Real.sqrt 2)
      (fun t ω => (X t ω - Y t ω) / Real.sqrt 2)) P := by
  classical
  refine hZ.of_isGaussianProcess fun i => ?_
  rcases i with t | t
  · refine ⟨{Sum.inl t, Sum.inr t}, ?_⟩
    refine ⟨{ toFun x := (x ⟨Sum.inl t, by simp⟩ + x ⟨Sum.inr t, by simp⟩) / Real.sqrt 2
              map_add' x y := by simp; ring
              map_smul' c x := by simp; ring
              cont := by fun_prop }, fun ω => ?_⟩
    simp [Finset.restrict_def]
  · refine ⟨{Sum.inl t, Sum.inr t}, ?_⟩
    refine ⟨{ toFun x := (x ⟨Sum.inl t, by simp⟩ - x ⟨Sum.inr t, by simp⟩) / Real.sqrt 2
              map_add' x y := by simp; ring
              map_smul' c x := by simp; ring
              cont := by fun_prop }, fun ω => ?_⟩
    simp [Finset.restrict_def]

/-- **Rotation invariance of planar Brownian motion.**  For independent Brownian motions `X, Y`,
`(X + Y)/√2` and `(X - Y)/√2` are Brownian motions and are independent. -/
theorem isBrownianReal_rotate (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) :
    IsBrownianReal (fun t ω => (X t ω + Y t ω) / Real.sqrt 2) P ∧
    IsBrownianReal (fun t ω => (X t ω - Y t ω) / Real.sqrt 2) P ∧
    IndepFun (fun ω t => (X t ω + Y t ω) / Real.sqrt 2)
      (fun ω t => (X t ω - Y t ω) / Real.sqrt 2) P := by
  have hZ := isGaussianProcess_sumElim_of_indepFun hX.isGaussianProcess hY.isGaussianProcess hXY
  have hR := isGaussianProcess_rotate hZ
  have := hX.isGaussianProcess.isProbabilityMeasure
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have eU : ∀ t ω, (X t ω + Y t ω) / Real.sqrt 2 =
      (Real.sqrt 2)⁻¹ * X t ω + (Real.sqrt 2)⁻¹ * Y t ω := fun t ω => by ring
  have eV : ∀ t ω, (X t ω - Y t ω) / Real.sqrt 2 =
      (Real.sqrt 2)⁻¹ * X t ω + (-(Real.sqrt 2)⁻¹) * Y t ω := fun t ω => by ring
  have covUU : ∀ s t : ℝ≥0, cov[fun ω => (X s ω + Y s ω) / Real.sqrt 2,
      fun ω => (X t ω + Y t ω) / Real.sqrt 2; P] = min s t := fun s t => by
    simp_rw [eU]
    rw [cov_rot hX hY hXY]
    have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * ((min s t : ℝ≥0) : ℝ) +
        (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * ((min s t : ℝ≥0) : ℝ) = ((min s t : ℝ≥0) : ℝ) := by
      rw [hr]; ring
    exact this
  have covVV : ∀ s t : ℝ≥0, cov[fun ω => (X s ω - Y s ω) / Real.sqrt 2,
      fun ω => (X t ω - Y t ω) / Real.sqrt 2; P] = min s t := fun s t => by
    simp_rw [eV]
    rw [cov_rot hX hY hXY]
    have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * ((min s t : ℝ≥0) : ℝ) +
        (-(Real.sqrt 2)⁻¹) * (-(Real.sqrt 2)⁻¹) * ((min s t : ℝ≥0) : ℝ) =
          ((min s t : ℝ≥0) : ℝ) := by
      rw [neg_mul_neg, hr]; ring
    exact this
  have covUV : ∀ s t : ℝ≥0, cov[fun ω => (X s ω + Y s ω) / Real.sqrt 2,
      fun ω => (X t ω - Y t ω) / Real.sqrt 2; P] = 0 := fun s t => by
    simp_rw [eU, eV]
    rw [cov_rot hX hY hXY]
    ring
  have mean : ∀ (c : ℝ), ∀ t, P[fun ω => (X t ω + c * Y t ω) / Real.sqrt 2] = 0 := fun c t => by
    have h1 := hX.integrable_eval t
    have h2 := hY.integrable_eval t
    rw [integral_div, integral_add h1 (h2.const_mul c), integral_const_mul, hX.integral_eval,
      hY.integral_eval]
    simp
  have hU : IsGaussianProcess (fun t ω => (X t ω + Y t ω) / Real.sqrt 2) P :=
    hR.comp_right Sum.inl
  have hV : IsGaussianProcess (fun t ω => (X t ω - Y t ω) / Real.sqrt 2) P :=
    hR.comp_right Sum.inr
  have hUp : IsPreBrownianReal (fun t ω => (X t ω + Y t ω) / Real.sqrt 2) P :=
    hU.isPreBrownianReal_of_covariance (fun t => by simpa using mean 1 t)
      (fun s t hst => by rw [covUU, min_eq_left hst])
  have hVp : IsPreBrownianReal (fun t ω => (X t ω - Y t ω) / Real.sqrt 2) P :=
    hV.isPreBrownianReal_of_covariance
      (fun t => by simpa [sub_eq_add_neg] using mean (-1) t)
      (fun s t hst => by rw [covVV, min_eq_left hst])
  refine ⟨⟨hUp, ?_⟩, ⟨hVp, ?_⟩, ?_⟩
  · filter_upwards [hX.cont, hY.cont] with ω h1 h2
    exact (h1.add h2).div_const _
  · filter_upwards [hX.cont, hY.cont] with ω h1 h2
    exact (h1.sub h2).div_const _
  · exact IsGaussianProcess.indepFun_of_covariance_eq_zero hR
      (fun t => hX.aemeasurable t |>.add (hY.aemeasurable t) |>.div_const _)
      (fun t => hX.aemeasurable t |>.sub (hY.aemeasurable t) |>.div_const _)
      covUV

end

end BipolarBusemann.Infrastructure.Brownian
