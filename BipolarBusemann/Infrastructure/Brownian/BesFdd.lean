module

public import BipolarBusemann.Infrastructure.Brownian.Bes3Kernel
public import BipolarBusemann.Infrastructure.Brownian.FddMarkov
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# BES(3) as the norm of a shifted three-dimensional Brownian motion: kernel and Markov property

Packet IP2, part B2.  Let `W = (W⁰, W¹, W²)` be three independent pre-Brownian motions on a probability
space (hypotheses `hW`, `hind`, `hm`), `x ≥ 0`, and `A^x_t = ‖x e₁ + W_t‖` (`besProcess`).

* `isGaussianProcess_triple`, `indep_triplePast_incr`: the triple is jointly Gaussian, and the increment
  `W_t - W_u` is independent of the past `σ`-algebra `triplePast W u` (uncorrelatedness);
* `measure_inter_pair_indep`: the conditional-law step for a past-measurable vector and an independent
  increment;
* `bes_step`: the one-step Markov property `P(E ∩ {A_t ∈ G}) = ∫_E q_{t-u}(A_u, G) dP`, where the kernel
  `q = besKernel` is identified by `law_norm_add` (the law of `‖v + Z‖` depends on `v` only through `‖v‖`);
* `besProcess_fdd`: the finite-dimensional distributions of `A^x` are the iterated `besKernel`s
  (`iterInt besKernel x`), also for `x = 0` (the `χ₃` entrance law is `besKernel s 0`).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- **Conditional law step.** If `V` is `m`-measurable and `D` is independent of `m` with law `ν`,
then for `E ∈ m`: `P(E ∩ {(V,D) ∈ S}) = ∫_E ν{d | (V ω, d) ∈ S} dP`. -/
theorem measure_inter_pair_indep {Ω β γ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {V : Ω → β} (hV : Measurable[m] V) {D : Ω → γ} (hD : Measurable D)
    (hind : Indep m (MeasurableSpace.comap D inferInstance) P) {ν : Measure γ} [SFinite ν]
    (hlaw : P.map D = ν) {E : Set Ω} (hE : MeasurableSet[m] E) {S : Set (β × γ)}
    (hS : MeasurableSet S) :
    P (E ∩ {ω | (V ω, D ω) ∈ S}) = ∫⁻ ω in E, ν (Prod.mk (V ω) ⁻¹' S) ∂P := by
  have hV' : Measurable V := hV.mono hm le_rfl
  have hEm : MeasurableSet E := hm _ hE
  haveI : IsFiniteMeasure ν := by rw [← hlaw]; infer_instance
  set μ : Measure Ω := P.restrict E with hμ
  set ρ : Measure (β × γ) := μ.map (fun ω => (V ω, D ω)) with hρ
  have hVD : Measurable fun ω => (V ω, D ω) := hV'.prodMk hD
  have hprod : ρ = (μ.map V).prod ν := by
    haveI : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
    refine Measure.ext_prod fun {A H} hA hH => ?_
    rw [hρ, Measure.map_apply hVD (hA.prod hH), Measure.prod_prod, Measure.map_apply hV' hA, hμ,
      Measure.restrict_apply (hVD (hA.prod hH)), Measure.restrict_apply (hV' hA), ← hlaw,
      Measure.map_apply hD hH]
    have hind' := (Indep_iff _ _ _).1 hind (E ∩ V ⁻¹' A) (D ⁻¹' H)
      (hE.inter (hV hA)) ⟨H, hH, rfl⟩
    rw [Set.inter_comm (V ⁻¹' A) E]
    rw [← hind']
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hmeas : Measurable fun a : β => ν (Prod.mk a ⁻¹' S) := measurable_measure_prodMk_left hS
  calc P (E ∩ {ω | (V ω, D ω) ∈ S}) = ρ S := by
        rw [hρ, Measure.map_apply hVD hS, hμ, Measure.restrict_apply (hVD hS), Set.inter_comm]
        rfl
    _ = ∫⁻ a, ν (Prod.mk a ⁻¹' S) ∂(μ.map V) := by rw [hprod, Measure.prod_apply hS]
    _ = ∫⁻ ω in E, ν (Prod.mk (V ω) ⁻¹' S) ∂P := by
        rw [lintegral_map hmeas hV']


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- Three independent pre-Brownian motions form a jointly Gaussian family. -/
lemma isGaussianProcess_triple (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) :
    IsGaussianProcess (fun (p : Fin 3 × ℝ≥0) ω => W p.1 p.2 ω) P where
  hasGaussianLaw I := by
    classical
    set J : Finset ℝ≥0 := I.image Prod.snd with hJ
    set Z : Fin 3 → Ω → (J → ℝ) := fun i ω => J.restrict (W i · ω) with hZ
    have hZg : ∀ i, HasGaussianLaw (Z i) P := fun i => (hW i).isGaussianProcess.hasGaussianLaw J
    have hZi : iIndepFun Z P := by
      refine hind.comp (fun i (f : ℝ≥0 → ℝ) => J.restrict f) (fun i => ?_)
      fun_prop
    have hg := iIndepFun.hasGaussianLaw hZg hZi
    let L : (Fin 3 → J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x p := x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp
        cont := by
          refine continuous_pi fun p => ?_
          exact (continuous_apply _).comp (continuous_apply _) }
    have := hg.map L
    convert this using 1
    ext ω p
    simp [L, Z]

/-- The past `σ`-algebra of the triple up to time `u`. -/
abbrev triplePast (W : Fin 3 → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (i : Fin 3) (s : ℝ≥0) (_ : s ≤ u), MeasurableSpace.comap (W i s) inferInstance

lemma triplePast_le (hm : ∀ i t, Measurable (W i t)) (u : ℝ≥0) :
    triplePast W u ≤ ‹MeasurableSpace Ω› := by
  refine iSup_le fun i => iSup_le fun s => iSup_le fun _ => ?_
  exact (hm i s).comap_le

lemma triplePast_mono (u v : ℝ≥0) (huv : u ≤ v) : triplePast W u ≤ triplePast W v := by
  refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => ?_
  exact le_iSup_of_le i (le_iSup_of_le s (le_iSup_of_le (hs.trans huv) le_rfl))

lemma measurable_triplePast (i : Fin 3) {s u : ℝ≥0} (hs : s ≤ u) :
    Measurable[triplePast W u] (W i s) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le i (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

/-- **Past and increment of a Brownian triple are independent.** -/
lemma indep_triplePast_incr (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hm : ∀ i t, Measurable (W i t))
    {u t : ℝ≥0} (hut : u ≤ t) :
    Indep (triplePast W u)
      (MeasurableSpace.comap (fun ω j => W j t ω - W j u ω) inferInstance) P := by
  classical
  have hG := isGaussianProcess_triple hW hind
  set X : (Fin 3 × Set.Iic u) → Ω → ℝ := fun p ω => W p.1 p.2.1 ω with hX
  set Y : Fin 3 → Ω → ℝ := fun j ω => W j t ω - W j u ω with hY
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    refine hG.of_isGaussianProcess ?_
    rintro (p | j)
    · exact ⟨{(p.1, p.2.1)},
        { toFun x := x ⟨(p.1, p.2.1), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, by simp [hX]⟩
    · exact ⟨{(j, t), (j, u)},
        { toFun x := x ⟨(j, t), by simp⟩ - x ⟨(j, u), by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp [hY]⟩
  have hcov : ∀ (p : Fin 3 × Set.Iic u) (j : Fin 3), cov[X p, Y j; P] = 0 := by
    intro p j
    obtain ⟨i, s, hs⟩ := p
    have hsu : s ≤ u := hs
    have hi : MemLp (W i s) 2 P := (hG.hasGaussianLaw_eval (i, s)).memLp_two
    have ht' : MemLp (W j t) 2 P := (hG.hasGaussianLaw_eval (j, t)).memLp_two
    have hu' : MemLp (W j u) 2 P := (hG.hasGaussianLaw_eval (j, u)).memLp_two
    simp only [hX, hY]
    by_cases hij : i = j
    · subst hij
      rw [covariance_fun_sub_right hi ht' hu', (hW i).covariance_eval, (hW i).covariance_eval,
        min_eq_left (hsu.trans hut), min_eq_left hsu, sub_self]
    · have hind2 : IndepFun (W i s) (fun ω => W j t ω - W j u ω) P := by
        have := hind.indepFun hij
        exact this.comp (φ := fun f : ℝ≥0 → ℝ => f s) (ψ := fun f : ℝ≥0 → ℝ => f t - f u)
          (by fun_prop) (by fun_prop)
      exact hind2.covariance_eq_zero hi (ht'.sub hu')
  have hI := IsGaussianProcess.indepFun_of_covariance_eq_zero hXY
    (fun p => (hm _ _).aemeasurable) (fun j => ((hm _ _).sub (hm _ _)).aemeasurable)
    (fun p j => hcov p j)
  have hle : triplePast W u ≤ MeasurableSpace.comap (fun ω (p : Fin 3 × Set.Iic u) => X p ω) inferInstance := by
    refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => ?_
    rw [← measurable_iff_comap_le]
    have : W i s = (fun f : (Fin 3 × Set.Iic u) → ℝ => f (i, ⟨s, hs⟩)) ∘ (fun ω p => X p ω) := rfl
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  exact indep_of_indep_of_le_left hI hle

/-- The law of the increment vector of a Brownian triple. -/
lemma law_triple_incr (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hm : ∀ i t, Measurable (W i t))
    {u t : ℝ≥0} (hut : u ≤ t) :
    P.map (fun ω j => W j t ω - W j u ω) = Measure.pi (fun _ : Fin 3 => gaussianReal 0 (t - u)) := by
  have hi : iIndepFun (fun j ω => W j t ω - W j u ω) P :=
    hind.comp (fun j (f : ℝ≥0 → ℝ) => f t - f u) (fun j => by fun_prop)
  refine ((iIndepFun_iff_map_fun_eq_pi_map (fun j => ((hm j t).sub (hm j u)).aemeasurable)).1 hi).trans ?_
  congr 1
  funext j
  have h := ((hW j).hasLaw_sub t u).map_eq
  have e : nndist (t : ℝ) (u : ℝ) = t - u := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hut,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hut))]
  convert h using 2
  exact e.symm

/-- The first axis vector `x e₁`. -/
noncomputable def axisVec (x : ℝ) : Fin 3 → ℝ := Pi.single 0 x

/-- The BES(3) process `A^x_t = ‖x e₁ + W_t‖` built from a Brownian triple. -/
noncomputable def besProcess (W : Fin 3 → ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (∑ j, (axisVec x j + W j t ω) ^ 2)

lemma bes_vec_measurable (x : ℝ) (u : ℝ≥0) :
    Measurable[triplePast W u] (fun ω (j : Fin 3) => axisVec x j + W j u ω) :=
  (@measurable_pi_iff Ω (Fin 3) (fun _ => ℝ) (triplePast W u) _ _).2
    fun j => (measurable_triplePast (W := W) j le_rfl).const_add _

lemma besProcess_measurable (hm : ∀ i t, Measurable (W i t)) (x : ℝ) (t : ℝ≥0) :
    Measurable[triplePast W t] (besProcess W x t) := by
  have hg : Measurable fun v : Fin 3 → ℝ => Real.sqrt (∑ j, v j ^ 2) := by fun_prop
  exact hg.comp (bes_vec_measurable (W := W) x t)

/-- **One-step Markov property of BES(3)** (B2): for `E` in the past up to time `u < t`,
`P(E ∩ {A_t ∈ G}) = ∫_E q_{t-u}(A_u, G) dP`. -/
theorem bes_step (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hm : ∀ i t, Measurable (W i t)) (x : ℝ)
    {u t : ℝ≥0} (hut : u < t) {E : Set Ω} (hE : MeasurableSet[triplePast W u] E) {G : Set ℝ}
    (hG : MeasurableSet G) :
    P (E ∩ besProcess W x t ⁻¹' G) =
      ∫⁻ ω in E, besKernel (t - u) (besProcess W x u ω) G ∂P := by
  have hs0 : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  set S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {q | Real.sqrt (∑ j, (q.1 j + q.2 j) ^ 2) ∈ G} with hS
  have hSm : MeasurableSet S := by
    have : Measurable fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => Real.sqrt (∑ j, (q.1 j + q.2 j) ^ 2) := by
      fun_prop
    exact this hG
  have key := measure_inter_pair_indep (P := P) (triplePast_le hm u)
    (V := fun ω (j : Fin 3) => axisVec x j + W j u ω) (bes_vec_measurable x u)
    (D := fun ω j => W j t ω - W j u ω) (measurable_pi_iff.2 fun j => (hm j t).sub (hm j u))
    (indep_triplePast_incr hW hind hm hut.le) (law_triple_incr hW hind hm hut.le) hE hSm
  have h1 : E ∩ besProcess W x t ⁻¹' G = E ∩ {ω | ((fun ω (j : Fin 3) => axisVec x j + W j u ω) ω,
      (fun ω j => W j t ω - W j u ω) ω) ∈ S} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hS, besProcess]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> convert h2 using 3 <;> ring
  rw [h1, key]
  refine lintegral_congr fun ω => ?_
  have := law_norm_add (t - u) hs0 (fun j : Fin 3 => axisVec x j + W j u ω) hG
  simpa [hS, besProcess, Set.preimage] using this

lemma besProcess_zero_ae (hW : ∀ i, IsPreBrownianReal (W i) P) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂P, besProcess W x 0 ω = x := by
  have h : ∀ᵐ ω ∂P, ∀ j, W j 0 ω = 0 := ae_all_iff.2 fun j => (hW j).eval_zero_ae_eq_zero
  filter_upwards [h] with ω hω
  unfold besProcess
  have : ∑ j : Fin 3, (axisVec x j + W j 0 ω) ^ 2 = x ^ 2 := by
    simp only [hω, add_zero, axisVec]
    rw [Fin.sum_univ_three]
    simp [Pi.single_apply]
  rw [this, Real.sqrt_sq hx]

lemma besProcess_pos_ae (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hm : ∀ i t, Measurable (W i t)) (x : ℝ)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, besProcess W x t ω ∈ Set.Ioi 0 := by
  have h := bes_step hW hind hm x ht (E := Set.univ) (MeasurableSet.univ) (G := (Set.Ioi 0)ᶜ)
    measurableSet_Ioi.compl
  simp only [Set.univ_inter, besKernel_compl, lintegral_zero] at h
  rw [ae_iff]
  convert h using 2
  ext ω; simp

/-- **B2: finite-dimensional distributions of BES(3).**  For a Brownian triple and `x ≥ 0`,
`A^x_t = ‖x e₁ + W_t‖` has the iterated BES(3) kernels as finite-dimensional distributions. -/
theorem besProcess_fdd (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hm : ∀ i t, Measurable (W i t)) {x : ℝ}
    (hx : 0 ≤ x) (k : ℕ) (t : Fin k → ℝ≥0) (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    (Φ : (Fin k → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun i => besProcess W x (t i) ω) ∂P = iterInt besKernel x k t Φ := by
  have h := lintegral_fdd (P := P) (m := triplePast W) (triplePast_le hm) (fun a b h => triplePast_mono a b h)
    (X := besProcess W x) (fun v => besProcess_measurable hm x v) (besProcess_zero_ae hW hx)
    besKernel measurableSet_Ioi besKernel_compl
    (fun u t hut E hE G hG _ => bes_step hW hind hm x hut hE hG) k t ht ht0 Φ hΦ
  rw [← h]
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | ∀ i, besProcess W x (t i) ω ∈ Set.Ioi 0} := by
    have : ∀ᵐ ω ∂P, ∀ i, besProcess W x (t i) ω ∈ Set.Ioi 0 :=
      ae_all_iff.2 fun i => besProcess_pos_ae hW hind hm x (ht0 i)
    exact this
  rw [Measure.restrict_eq_self_of_ae_mem hae]

end

end BipolarBusemann.Infrastructure.Brownian
