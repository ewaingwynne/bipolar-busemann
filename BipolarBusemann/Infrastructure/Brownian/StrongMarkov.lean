module

public import BipolarBusemann.Infrastructure.Brownian.Stopping
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.Basic

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/StrongMarkov.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# The strong Markov property for Brownian motion: one fixed-lag increment

For a Brownian motion `B` with continuous paths and a stopping time `τ` of its natural filtration
we prove, for `A ∈ F_τ`, `s ≥ 0` and `G` Borel,
`P (A ∩ {B (τ + s) - B τ ∈ G}) = P A * N(0, s) G`
(`strongMarkov_increment`; `strongMarkov_increment_ae` for almost surely finite `τ`;
`strongMarkov_increment_inter_ne_top` for arbitrary `τ`, intersected with `{τ < ⊤}`).

The proof approximates `τ` from above by the dyadic stopping times `τ_m = ⌈2^m τ⌉ / 2^m`
(`dyadicApprox`), uses the weak Markov property of Mathlib
(`ProbabilityTheory.IsPreBrownianReal.indepFun_shift`) on each of the countably many values of
`τ_m`, and lets `m → ∞` using continuity of paths, first against bounded continuous test
functions and then for Borel sets by uniqueness of finite Borel measures.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

section Aux

/-- The weak Markov property at a fixed time, in the form `E ∈ F_q`. -/
lemma measure_inter_incr_eq [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (q s : ℝ≥0) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B hm q] E) {G : Set ℝ} (hG : MeasurableSet G) :
    P (E ∩ {ω | B (q + s) ω - B q ω ∈ G}) = P E * gaussianReal 0 s G := by
  have hind := hB.indepFun_shift q
  rw [Filtration.natural_eq_comap] at hE
  obtain ⟨T, hT, rfl⟩ := hE
  have hS : MeasurableSet {x : ℝ≥0 → ℝ | x s ∈ G} := measurable_pi_apply s hG
  have h1 := hind.measure_inter_preimage_eq_mul _ _ hS hT
  have h2 : P ((fun ω t => B (q + t) ω - B q ω) ⁻¹' {x : ℝ≥0 → ℝ | x s ∈ G}) =
      gaussianReal 0 s G := ((hB.shift q).hasLaw_eval s).measure_eq (p := (· ∈ G)) hG
  rw [Set.inter_comm, mul_comm]
  rw [← h2]
  exact h1

lemma measurable_uncurry_path (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) : Measurable (Function.uncurry B) :=
  measurable_uncurry_of_continuous_of_measurable hc fun t => (hm t).measurable

lemma measurable_incr (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) (s : ℝ≥0) :
    Measurable fun ω => B (σ ω + s) ω - B (σ ω) ω := by
  have hM := measurable_uncurry_path hm hc
  have h1 : Measurable fun ω => B (σ ω + s) ω := hM.comp ((hσ.add_const s).prodMk measurable_id)
  have h2 : Measurable fun ω => B (σ ω) ω := hM.comp (hσ.prodMk measurable_id)
  exact h1.sub h2

lemma measurable_dyadicUp (m : ℕ) : Measurable (dyadicUp m) := by
  have h : Measurable fun x : ℝ≥0 => ⌈(2 : ℝ≥0) ^ m * x⌉₊ :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  exact (measurable_from_nat (f := fun n : ℕ => dyadicPt m n)).comp h

end Aux

section Level

variable [IsProbabilityMeasure P]

/-- The increment law along the dyadic approximation `τ_m`, restricted to `A ∩ {τ < ⊤}`. -/
lemma map_incr_dyadic (hB : IsPreBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (s : ℝ≥0) (m : ℕ) :
    (P.restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω => B (dyadicUp m ((τ ω).untopD 0) + s) ω - B (dyadicUp m ((τ ω).untopD 0)) ω) =
      P (A ∩ {ω | τ ω ≠ ⊤}) • gaussianReal 0 s := by
  have hτm := isStoppingTime_dyadicApprox hτ m
  set X : Ω → ℝ :=
    fun ω => B (dyadicUp m ((τ ω).untopD 0) + s) ω - B (dyadicUp m ((τ ω).untopD 0)) ω with hX
  have hXm : Measurable X :=
    measurable_incr hm hc ((measurable_dyadicUp m).comp (hτ.measurable'.untopD 0)) s
  set A' := A ∩ {ω | τ ω ≠ ⊤} with hA'
  set E : ℕ → Set Ω := fun k => A ∩ {ω | dyadicApprox τ m ω = (dyadicPt m k : ℝ≥0)} with hE
  have hEF : ∀ k, MeasurableSet[Filtration.natural B hm (dyadicPt m k)] (E k) := by
    intro k
    have hA2 : MeasurableSet[hτm.measurableSpace] A := measurableSpace_le_dyadicApprox hτ m _ hA
    exact (hτm.measurableSet_inter_eq_iff A (dyadicPt m k)).1
      (hA2.inter (hτm.measurableSet_eq' (dyadicPt m k)))
  have hEm : ∀ k, MeasurableSet (E k) := fun k => (Filtration.natural B hm).le _ _ (hEF k)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun ω hj hk => hjk ?_
    have h1 := hj.2
    have h2 := hk.2
    simp only [mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact dyadicPt_injective m (WithTop.coe_injective h2)
  have hunion : A' = ⋃ k, E k := by
    ext ω
    simp only [hA', hE, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hAω, hne⟩
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
      refine ⟨⌈(2 : ℝ≥0) ^ m * x⌉₊, hAω, ?_⟩
      rw [dyadicApprox_of_coe hx.symm]
      rfl
    · rintro ⟨k, hAω, hk⟩
      refine ⟨hAω, fun h => ?_⟩
      rw [dyadicApprox_of_top h] at hk
      exact WithTop.top_ne_coe hk
  refine Measure.ext fun G hG => ?_
  have hset : A' ∩ X ⁻¹' G =
      ⋃ k, E k ∩ {ω | B (dyadicPt m k + s) ω - B (dyadicPt m k) ω ∈ G} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hXG⟩
      have hω' := hω
      rw [hunion] at hω'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hω'
      refine ⟨k, hk, ?_⟩
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hω.2
      have h1 := hk.2
      simp only [mem_ofPred_eq] at h1
      rw [dyadicApprox_of_coe hx.symm] at h1
      have h2 : dyadicUp m x = dyadicPt m k := WithTop.coe_injective h1
      have hx' : (τ ω).untopD 0 = x := by rw [← hx]; rfl
      rw [← h2]
      simp only [hX, hx'] at hXG
      exact hXG
    · rintro ⟨k, hk, hG'⟩
      have hω : ω ∈ A' := by rw [hunion]; exact mem_iUnion.2 ⟨k, hk⟩
      refine ⟨hω, ?_⟩
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hω.2
      have h1 := hk.2
      simp only [mem_ofPred_eq] at h1
      rw [dyadicApprox_of_coe hx.symm] at h1
      have h2 : dyadicUp m x = dyadicPt m k := WithTop.coe_injective h1
      have hx' : (τ ω).untopD 0 = x := by rw [← hx]; rfl
      simp only [hX, hx', h2]
      exact hG'
  have hmain : P (A' ∩ X ⁻¹' G) = P A' * gaussianReal 0 s G := by
    rw [hset, measure_iUnion, hunion, measure_iUnion hdisj hEm, ← ENNReal.tsum_mul_right]
    · refine tsum_congr fun k => measure_inter_incr_eq hB hm (dyadicPt m k) s (hEF k) hG
    · intro j k hjk
      exact (hdisj hjk).mono inter_subset_left inter_subset_left
    · intro k
      refine (hEm k).inter ?_
      exact (measurable_incr hm hc (σ := fun _ => dyadicPt m k) measurable_const s) hG
  rw [Measure.map_apply hXm hG, Measure.restrict_apply (hXm hG), Measure.smul_apply, smul_eq_mul,
    Set.inter_comm]
  exact hmain

end Level

section Main

variable [IsProbabilityMeasure P]

/-- The law of the fixed-lag increment at `τ`, restricted to `A ∩ {τ < ⊤}`, is `P (A ∩ {τ < ⊤})`
times `N(0, s)`. -/
lemma map_incr_eq (hB : IsPreBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (s : ℝ≥0) :
    (P.restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω => B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω) =
      P (A ∩ {ω | τ ω ≠ ⊤}) • gaussianReal 0 s := by
  set μ := P.restrict (A ∩ {ω | τ ω ≠ ⊤}) with hμ
  have hτ0 : Measurable fun ω => (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hXm : Measurable fun ω => B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω :=
    measurable_incr hm hc hτ0 s
  have hXmm : ∀ m : ℕ, Measurable fun ω =>
      B (dyadicUp m ((τ ω).untopD 0) + s) ω - B (dyadicUp m ((τ ω).untopD 0)) ω :=
    fun m => measurable_incr hm hc ((measurable_dyadicUp m).comp hτ0) s
  have : IsFiniteMeasure (μ.map fun ω => B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω) :=
    inferInstance
  have : IsFiniteMeasure (P (A ∩ {ω | τ ω ≠ ⊤}) • gaussianReal 0 s) :=
    ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hXm.aemeasurable f.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun m : ℕ => ∫ ω, f (B (dyadicUp m ((τ ω).untopD 0) + s) ω -
      B (dyadicUp m ((τ ω).untopD 0)) ω) ∂μ) atTop
      (𝓝 (∫ ω, f (B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro m
      exact (f.continuous.measurable.comp (hXmm m)).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      exact ae_of_all _ fun ω => f.norm_coe_le_norm _
    · refine ae_of_all _ fun ω => ?_
      have h1 := ((hc ω).tendsto ((τ ω).untopD 0 + s)).comp
        ((tendsto_dyadicUp ((τ ω).untopD 0)).add_const s)
      have h2 := (hc ω).tendsto ((τ ω).untopD 0) |>.comp (tendsto_dyadicUp ((τ ω).untopD 0))
      exact (f.continuous.tendsto _).comp (h1.sub h2)
  have hconst : ∀ m : ℕ, ∫ ω, f (B (dyadicUp m ((τ ω).untopD 0) + s) ω -
      B (dyadicUp m ((τ ω).untopD 0)) ω) ∂μ =
      ∫ x, f x ∂(P (A ∩ {ω | τ ω ≠ ⊤}) • gaussianReal 0 s) := by
    intro m
    rw [← map_incr_dyadic hB hm hc hτ hA s m,
      integral_map (hXmm m).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Strong Markov property, fixed-lag increment, on `{τ < ⊤}`.**  For any stopping time `τ`
of the natural filtration of a Brownian motion with continuous paths, `A ∈ F_τ`, `s ≥ 0` and
Borel `G`, `P (A ∩ {τ < ⊤} ∩ {B (τ + s) - B τ ∈ G}) = P (A ∩ {τ < ⊤}) * N(0, s) G`. -/
theorem strongMarkov_increment_inter_ne_top (hB : IsBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (s : ℝ≥0) {G : Set ℝ}
    (hG : MeasurableSet G) :
    P (A ∩ {ω | τ ω ≠ ⊤} ∩
        {ω | B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω ∈ G}) =
      P (A ∩ {ω | τ ω ≠ ⊤}) * gaussianReal 0 s G := by
  have hXm : Measurable fun ω => B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω :=
    measurable_incr hm hc (hτ.measurable'.untopD 0) s
  have h := congrArg (fun μ : Measure ℝ => μ G)
    (map_incr_eq hB.toIsPreBrownianReal hm hc hτ hA s)
  simp only [Measure.map_apply hXm hG, Measure.restrict_apply (hXm hG), Measure.smul_apply,
    smul_eq_mul] at h
  rw [Set.inter_comm _ (A ∩ {ω | τ ω ≠ ⊤})] at h
  exact h

end Main

end

end BipolarBusemann.Infrastructure.Brownian
