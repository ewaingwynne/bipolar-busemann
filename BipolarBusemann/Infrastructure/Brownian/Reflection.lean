module

public import BipolarBusemann.Infrastructure.Brownian.StrongMarkov
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Strong Markov with random lag, the Markov step, and the reflection principle

Packet IP2, part B1.  For a Brownian motion `B` with continuous paths and the natural filtration `F`:

* `lintegral_lagIncr_neg`, `measure_lagIncr_neg`: at a stopping time `τ`, the increment
  `B(τ + S) - B τ` over an `F_τ`-measurable lag `S` is symmetric (derived from the vendored fixed-lag
  strong Markov property by dyadic approximation of `S`);
* `measure_inter_add_incr`: the Markov step `P(E ∩ {x + B_{u+s} ∈ G}) = ∫_E N(x + B_u, s)(G) dP`;
* `killedDens s a y = g_s(y - a) - g_s(y + a)`: the transition density of Brownian motion killed at `0`;
* `reflection_killed`: `P[E, x + B > 0 on [0,t], x + B_t ∈ G] = ∫_E ∫_G p⁰_{t-u}(x + B_u, y) dy dP` for
  `E ∈ F_u` on which the path is positive on `[0,u]` and Borel `G ⊆ (0,∞)`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma exists_bound (F : ℝ →ᵇ ℝ≥0) : ∃ C : ℝ≥0, ∀ x, F x ≤ C := by
  obtain ⟨C, hC⟩ := F.bounded
  refine ⟨F 0 + C.toNNReal, fun x => ?_⟩
  have := hC x 0
  rw [NNReal.dist_eq] at this
  have h2 : (F x : ℝ) ≤ F 0 + C := by
    have := (abs_le.1 this).2; linarith
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h2.trans (by simp [Real.coe_toNNReal', le_max_left])

lemma measurable_coeBCF (F : ℝ →ᵇ ℝ≥0) : Measurable fun x : ℝ => (F x : ℝ≥0∞) :=
  ENNReal.continuous_coe.measurable.comp F.continuous.measurable

lemma continuous_coeBCF (F : ℝ →ᵇ ℝ≥0) : Continuous fun x : ℝ => (F x : ℝ≥0∞) :=
  ENNReal.continuous_coe.comp F.continuous

/-- measurability of the random-lag increment -/
lemma measurable_lagIncr (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {σ S : Ω → ℝ≥0} (hσ : Measurable σ) (hS : Measurable S) :
    Measurable fun ω => B (σ ω + S ω) ω - B (σ ω) ω := by
  have hM := measurable_uncurry_path hm hc
  have h1 : Measurable fun ω => B (σ ω + S ω) ω := hM.comp ((hσ.add hS).prodMk measurable_id)
  have h2 : Measurable fun ω => B (σ ω) ω := hM.comp (hσ.prodMk measurable_id)
  exact h1.sub h2

/-- **Strong Markov property with an `F_τ`-measurable random lag, symmetry form.** -/
theorem lintegral_lagIncr_neg [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {S : Ω → ℝ≥0} (hS : Measurable[hτ.measurableSpace] S) (f : ℝ →ᵇ ℝ≥0) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
        f (-(B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω)) ∂P =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, f (B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω) ∂P := by
  have hτ0 : Measurable fun ω => (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hSm : Measurable S := hS.mono hτ.measurableSpace_le le_rfl
  set A' := A ∩ {ω | τ ω ≠ ⊤} with hA'
  have hA'm : MeasurableSet A' :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton _).compl.preimage hτ.measurable')
  -- the level-`m` statement
  have hlevel : ∀ m : ℕ, ∫⁻ ω in A', f (-(B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω)) ∂P =
      ∫⁻ ω in A', f (B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω - B ((τ ω).untopD 0) ω) ∂P := by
    intro m
    set E : ℕ → Set Ω := fun k => A ∩ {ω | ⌈(2 : ℝ≥0) ^ m * S ω⌉₊ = k} with hE
    have hEF : ∀ k, MeasurableSet[hτ.measurableSpace] (E k) := fun k => by
      refine hA.inter ?_
      have : Measurable[hτ.measurableSpace] fun ω => ⌈(2 : ℝ≥0) ^ m * S ω⌉₊ :=
        Nat.measurable_ceil.comp (measurable_const.mul hS)
      exact this (measurableSet_singleton k)
    have hEm : ∀ k, MeasurableSet (E k ∩ {ω | τ ω ≠ ⊤}) := fun k =>
      (hτ.measurableSpace_le _ (hEF k)).inter ((measurableSet_singleton _).compl.preimage hτ.measurable')
    have hunion : A' = ⋃ k, (E k ∩ {ω | τ ω ≠ ⊤}) := by
      ext ω; simp [hA', hE]
    have hdisj : Pairwise (Function.onFun Disjoint fun k => E k ∩ {ω | τ ω ≠ ⊤}) := by
      intro j k hjk
      refine Set.disjoint_left.2 fun ω h1 h2 => hjk ?_
      exact h1.1.2.symm.trans h2.1.2
    have hm1 : Measurable fun ω => (f (-(B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω)) : ℝ≥0∞) :=
      (measurable_coeBCF f).comp (measurable_lagIncr hm hc hτ0 ((measurable_dyadicUp m).comp hSm)).neg
    have hm2 : Measurable fun ω => (f (B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω) : ℝ≥0∞) :=
      (measurable_coeBCF f).comp (measurable_lagIncr hm hc hτ0 ((measurable_dyadicUp m).comp hSm))
    rw [hunion, lintegral_iUnion hEm hdisj, lintegral_iUnion hEm hdisj]
    refine tsum_congr fun k => ?_
    have hlag : ∀ ω ∈ E k, dyadicUp m (S ω) = dyadicPt m k := by
      intro ω hω
      simp only [dyadicUp]
      rw [hω.2]
    have hmap := map_incr_eq hB.toIsPreBrownianReal hm hc hτ (hEF k) (dyadicPt m k)
    have hXm := measurable_incr hm hc hτ0 (dyadicPt m k)
    have e1 : ∫⁻ ω in E k ∩ {ω | τ ω ≠ ⊤}, f (-(B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω)) ∂P =
        ∫⁻ x, f (-x) ∂((P.restrict (E k ∩ {ω | τ ω ≠ ⊤})).map
          (fun ω => B ((τ ω).untopD 0 + dyadicPt m k) ω - B ((τ ω).untopD 0) ω)) := by
      rw [lintegral_map (f := fun x => (f (-x) : ℝ≥0∞)) ((measurable_coeBCF f).comp measurable_neg) hXm]
      exact setLIntegral_congr_fun (hEm k) fun ω hω => by rw [hlag ω hω.1]
    have e2 : ∫⁻ ω in E k ∩ {ω | τ ω ≠ ⊤}, f (B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω) ∂P =
        ∫⁻ x, f x ∂((P.restrict (E k ∩ {ω | τ ω ≠ ⊤})).map
          (fun ω => B ((τ ω).untopD 0 + dyadicPt m k) ω - B ((τ ω).untopD 0) ω)) := by
      rw [lintegral_map (measurable_coeBCF f) hXm]
      exact setLIntegral_congr_fun (hEm k) fun ω hω => by rw [hlag ω hω.1]
    rw [e1, e2, hmap, lintegral_smul_measure, lintegral_smul_measure]
    congr 1
    have := lintegral_map (μ := gaussianReal 0 (dyadicPt m k)) (f := fun x => (f x : ℝ≥0∞))
      (measurable_coeBCF f) (measurable_neg (G := ℝ))
    simp only [gaussianReal_map_neg, neg_zero] at this
    exact this.symm
  -- the limit
  have hlim : ∀ g : ℝ → ℝ, Continuous g → ∀ (F : ℝ →ᵇ ℝ≥0) ,
      Tendsto (fun m : ℕ => ∫⁻ ω in A', F (g (B ((τ ω).untopD 0 + dyadicUp m (S ω)) ω -
        B ((τ ω).untopD 0) ω)) ∂P) atTop
        (𝓝 (∫⁻ ω in A', F (g (B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω)) ∂P)) := by
    intro g hg F
    obtain ⟨C, hC⟩ := exists_bound F
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞)) ?_ ?_ ?_ ?_
    · intro m
      exact (measurable_coeBCF F).comp (hg.measurable.comp
        (measurable_lagIncr hm hc hτ0 ((measurable_dyadicUp m).comp hSm)))
    · intro m
      refine ae_of_all _ fun ω => ?_
      exact ENNReal.coe_le_coe.2 (hC _)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · refine ae_of_all _ fun ω => ?_
      have h1 := ((hc ω).tendsto ((τ ω).untopD 0 + S ω)).comp
        ((tendsto_dyadicUp (S ω)).const_add ((τ ω).untopD 0))
      have h2 : Tendsto (fun m : ℕ => B ((τ ω).untopD 0) ω) atTop (𝓝 (B ((τ ω).untopD 0) ω)) :=
        tendsto_const_nhds
      exact ((continuous_coeBCF F).tendsto _).comp ((hg.tendsto _).comp (h1.sub h2))
  have l1 := hlim (fun x => -x) continuous_neg f
  have l2 := hlim (fun x => x) continuous_id f
  exact tendsto_nhds_unique (Tendsto.congr (fun m => hlevel m) l1) l2

/-- Set form of the symmetric strong Markov property with random lag. -/
theorem measure_lagIncr_neg [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {S : Ω → ℝ≥0} (hS : Measurable[hτ.measurableSpace] S) {G : Set ℝ} (hG : MeasurableSet G) :
    P (A ∩ {ω | τ ω ≠ ⊤} ∩
        {ω | B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω ∈ Neg.neg ⁻¹' G}) =
      P (A ∩ {ω | τ ω ≠ ⊤} ∩
        {ω | B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω ∈ G}) := by
  have hτ0 : Measurable fun ω => (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hSm : Measurable S := hS.mono hτ.measurableSpace_le le_rfl
  have hDm := measurable_lagIncr hm hc hτ0 hSm
  set D : Ω → ℝ := fun ω => B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω with hD
  set μ : Measure ℝ := (P.restrict (A ∩ {ω | τ ω ≠ ⊤})).map D with hμ
  have hA' : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton _).compl.preimage hτ.measurable')
  have key : μ.map Neg.neg = μ := by
    haveI : IsFiniteMeasure μ := by rw [hμ]; infer_instance
    haveI : IsFiniteMeasure (μ.map Neg.neg) := by infer_instance
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have e1 : ∫⁻ x, (f x : ℝ≥0∞) ∂(μ.map Neg.neg) = ∫⁻ x, (f (-x) : ℝ≥0∞) ∂μ :=
      lintegral_map (f := fun x => (f x : ℝ≥0∞)) (measurable_coeBCF f) measurable_neg
    have e2 : ∫⁻ x, (f (-x) : ℝ≥0∞) ∂μ = ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, (f (-(D ω)) : ℝ≥0∞) ∂P :=
      lintegral_map (f := fun x => (f (-x) : ℝ≥0∞)) ((measurable_coeBCF f).comp measurable_neg) hDm
    have e3 : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, (f (D ω) : ℝ≥0∞) ∂P :=
      lintegral_map (f := fun x => (f x : ℝ≥0∞)) (measurable_coeBCF f) hDm
    rw [e1, e2, e3]
    exact lintegral_lagIncr_neg hB hm hc hτ hA hS f
  have h1 := congrArg (fun ν : Measure ℝ => ν G) key
  simp only [Measure.map_apply measurable_neg hG] at h1
  rw [hμ, Measure.map_apply hDm hG, Measure.map_apply hDm (measurable_neg hG),
    Measure.restrict_apply (hDm (measurable_neg hG)), Measure.restrict_apply (hDm hG)] at h1
  convert h1 using 2 <;> ext <;> simp [hD, and_comm]

/-- **Markov step for shifted Brownian motion**: for `E ∈ F_u`, the conditional law of `x + B (u+s)`
given `F_u` is `N(x + B u, s)`. -/
theorem measure_inter_add_incr [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (u s : ℝ≥0) (x : ℝ) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B hm u] E) {G : Set ℝ} (hG : MeasurableSet G) :
    P (E ∩ {ω | x + B (u + s) ω ∈ G}) = ∫⁻ ω in E, gaussianReal (x + B u ω) s G ∂P := by
  have hle : ∀ t, Filtration.natural B hm t ≤ ‹MeasurableSpace Ω› :=
    fun t => (Filtration.natural B hm).le t
  have hEm : MeasurableSet E := hle u _ hE
  have hBu : Measurable[Filtration.natural B hm u] (B u) :=
    (Filtration.stronglyAdapted_natural hm u).measurable
  have hXu : Measurable[Filtration.natural B hm u] fun ω => x + B u ω := hBu.const_add x
  have hXu' : Measurable fun ω => x + B u ω := hXu.mono (hle u) le_rfl
  have hBt : Measurable (B (u + s)) := (hm _).measurable
  have hΔ : Measurable fun ω => B (u + s) ω - B u ω := hBt.sub ((hm u).measurable)
  set μ : Measure Ω := P.restrict E with hμ
  set ρ : Measure (ℝ × ℝ) := μ.map (fun ω => (x + B u ω, B (u + s) ω - B u ω)) with hρ
  have hρm : Measurable fun ω => (x + B u ω, B (u + s) ω - B u ω) := hXu'.prodMk hΔ
  have hprod : ρ = (μ.map fun ω => x + B u ω).prod (gaussianReal 0 s) := by
    refine Measure.ext_prod fun {A H} hA hH => ?_
    rw [hρ, Measure.map_apply hρm (hA.prod hH), Measure.prod_prod, Measure.map_apply hXu' hA,
      hμ, Measure.restrict_apply (hρm (hA.prod hH)), Measure.restrict_apply (hXu' hA)]
    have := measure_inter_incr_eq hB hm u s (E := E ∩ (fun ω => x + B u ω) ⁻¹' A)
      (by
        have h1 : MeasurableSet[Filtration.natural B hm u] ((fun ω => x + B u ω) ⁻¹' A) := hXu hA
        exact hE.inter h1) hH
    rw [Set.inter_comm ((fun ω => x + B u ω) ⁻¹' A) E, ← this]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
    tauto
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ∈ G} := measurable_add hG
  calc P (E ∩ {ω | x + B (u + s) ω ∈ G})
      = ρ {q | q.1 + q.2 ∈ G} := by
        rw [hρ, Measure.map_apply hρm hmeas, hμ, Measure.restrict_apply (hρm hmeas)]
        congr 1
        ext ω; simp [Set.mem_inter_iff]
        tauto
    _ = ∫⁻ a, gaussianReal 0 s ((a + ·) ⁻¹' G) ∂(μ.map fun ω => x + B u ω) := by
        rw [hprod, Measure.prod_apply hmeas]
        rfl
    _ = ∫⁻ ω in E, gaussianReal (x + B u ω) s G ∂P := by
        rw [lintegral_map (f := fun a => gaussianReal 0 s ((a + ·) ⁻¹' G)) ?_ hXu']
        · refine lintegral_congr fun ω => ?_
          have := congrArg (fun ν : Measure ℝ => ν G) (gaussianReal_map_const_add (μ := 0) (v := s) (x + B u ω))
          simp only [Measure.map_apply (measurable_const_add _) hG, zero_add] at this
          exact this
        · exact measurable_measure_prodMk_left (ν := gaussianReal 0 s) hmeas

/-- The transition density of Brownian motion killed at `0`:
`p⁰_s(a, y) = g_s(y - a) - g_s(y + a)`. -/
noncomputable def killedDens (s : ℝ≥0) (a y : ℝ) : ℝ :=
  gaussianPDFReal 0 s (y - a) - gaussianPDFReal 0 s (y + a)

section Hit

variable {ω : Ω}

lemma exists_hit_of_neg (hc : Continuous (B · ω)) {x : ℝ} {u t : ℝ≥0} (hut : u ≤ t)
    (hu : 0 < x + B u ω) (ht : x + B t ω ≤ 0) : hitLE B (-x) u ω ≤ t := by
  have hcon : ContinuousOn (fun v : ℝ≥0 => B v ω) (Set.Icc u t) := hc.continuousOn
  have hmem : -x ∈ Set.Icc (B t ω) (B u ω) := ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc' hut hcon hmem
  exact (hitLE_le_coe hv.1 hvx.le).trans (WithTop.coe_le_coe.2 hv.2)

lemma hit_value (hc : Continuous (B · ω)) {x : ℝ} {u t : ℝ≥0}
    (hu : 0 < x + B u ω) (h : hitLE B (-x) u ω ≤ t) :
    x + B ((hitLE B (-x) u ω).untopD 0) ω = 0 := by
  obtain ⟨v, hv1, hv2, hv3⟩ := (hitLE_le_coe_iff hc u t).1 h
  have hne : hitLE B (-x) u ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hr, WithTop.untopD_coe]
  obtain ⟨hur, hBr⟩ := hitLE_spec hc hr.symm
  by_contra hne0
  have hlt : B r ω < -x := lt_of_le_of_ne (by linarith) (fun h => hne0 (by linarith))
  have hcon : ContinuousOn (fun v : ℝ≥0 => B v ω) (Set.Icc u r) := hc.continuousOn
  have hmem : -x ∈ Set.Icc (B r ω) (B u ω) := ⟨hlt.le, by linarith⟩
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc' hur hcon hmem
  have h1 : hitLE B (-x) u ω ≤ w := hitLE_le_coe hw.1 hwx.le
  rw [← hr] at h1
  have h2 : r ≤ w := WithTop.coe_le_coe.1 h1
  have : w = r := le_antisymm hw.2 h2
  subst this
  linarith

end Hit

section Reflection

/-- Pointwise Gaussian identity behind the reflection principle. -/
lemma gaussianReal_eq_killed_add {a : ℝ} (ha : 0 < a) {s : ℝ≥0} (hs : s ≠ 0) {G : Set ℝ}
    (hG : MeasurableSet G) (hGp : G ⊆ Set.Ioi 0) :
    gaussianReal a s G = (∫⁻ y in G, ENNReal.ofReal (killedDens s a y)) +
      gaussianReal a s (Neg.neg ⁻¹' G) := by
  have h2 : gaussianReal a s (Neg.neg ⁻¹' G) = gaussianReal (-a) s G := by
    have := congrArg (fun ν : Measure ℝ => ν G) (gaussianReal_map_neg (μ := a) (v := s))
    simpa [Measure.map_apply measurable_neg hG] using this
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hc : 0 < (√(2 * Real.pi * (s : ℝ)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hpt : ∀ y ∈ G, gaussianPDF a s y =
      ENNReal.ofReal (killedDens s a y) + gaussianPDF (-a) s y := by
    intro y hy
    have hy0 : 0 < y := hGp hy
    simp only [gaussianPDF_def, gaussianPDFReal_def, killedDens, sub_zero, sub_neg_eq_add]
    rw [← ENNReal.ofReal_add]
    · congr 1; ring
    · have h1 : -(y + a) ^ 2 / (2 * (s : ℝ)) ≤ -(y - a) ^ 2 / (2 * (s : ℝ)) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      have := Real.exp_le_exp.2 h1
      nlinarith [mul_le_mul_of_nonneg_left this hc.le]
    · positivity
  rw [h2, gaussianReal_apply a hs, gaussianReal_apply (-a) hs,
    ← lintegral_add_right' _ (by fun_prop)]
  exact setLIntegral_congr_fun hG hpt

variable [IsProbabilityMeasure P]

lemma isStoppingTime_hitLE_const (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (a : ℝ) (u : ℝ≥0) :
    IsStoppingTime (Filtration.natural B hm) (hitLE B a u) := by
  have h := isStoppingTime_hitLEFrom hm hc a (isStoppingTime_const (Filtration.natural B hm) u)
  have e : hitLEFrom B a (fun _ => (u : WithTop ℝ≥0)) = hitLE B a u :=
    funext fun ω => hitLEFrom_of_coe rfl
  rwa [e] at h

/-- The reflection step: the dead part has the reflected mass. -/
lemma reflection_dead (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) {u t : ℝ≥0} (hut : u < t) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B hm u] E) (hEa : ∀ ω ∈ E, 0 < x + B u ω)
    {G : Set ℝ} (hG : MeasurableSet G) (hGp : G ⊆ Set.Ioi 0) :
    P (E ∩ {ω | hitLE B (-x) u ω ≤ t} ∩ {ω | x + B t ω ∈ G}) =
      P (E ∩ {ω | x + B t ω ∈ Neg.neg ⁻¹' G}) := by
  have hτ := isStoppingTime_hitLE_const hm hc (-x) u
  set τ : Ω → WithTop ℝ≥0 := hitLE B (-x) u with hτdef
  set Dd : Set Ω := {ω | τ ω ≤ t} with hDd
  set A := E ∩ Dd with hA
  have hEτ : MeasurableSet[hτ.measurableSpace] E := by
    have h1 : MeasurableSet[(isStoppingTime_const (Filtration.natural B hm) u).measurableSpace] E := by
      rw [IsStoppingTime.measurableSpace_const]; exact hE
    refine (isStoppingTime_const (Filtration.natural B hm) u).measurableSpace_mono hτ ?_ _ h1
    intro ω
    exact le_sInf (by rintro _ ⟨v, rfl, hv, -⟩; exact WithTop.coe_le_coe.2 hv)
  have hDτ : MeasurableSet[hτ.measurableSpace] Dd := hτ.measurableSet_le' t
  have hAτ : MeasurableSet[hτ.measurableSpace] A := hEτ.inter hDτ
  set S : Ω → ℝ≥0 := fun ω => t - (τ ω).untopD 0 with hS
  have hSm : Measurable[hτ.measurableSpace] S := measurable_const.sub (hτ.measurable.untopD 0)
  have key := measure_lagIncr_neg hB hm hc hτ hAτ hSm hG
  have hA_val : ∀ ω ∈ A, τ ω ≠ ⊤ ∧
      B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω = x + B t ω := by
    intro ω hω
    have hle' : τ ω ≤ t := hω.2
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle'
    refine ⟨hne, ?_⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    have hrt : r ≤ t := by rw [← hr] at hle'; exact WithTop.coe_le_coe.1 hle'
    have hv := hit_value (hc ω) (t := t) (hEa ω hω.1) hle'
    rw [show hitLE B (-x) u ω = (r : WithTop ℝ≥0) from hr.symm, WithTop.untopD_coe] at hv
    simp only [hS, ← hr, WithTop.untopD_coe]
    rw [add_tsub_cancel_of_le hrt]
    linarith
  have e1 : E ∩ Dd ∩ {ω | x + B t ω ∈ G} =
      A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω ∈ G} := by
    ext ω; constructor
    · rintro ⟨h1, h2⟩
      have := hA_val ω h1
      exact ⟨⟨h1, this.1⟩, by rw [Set.mem_ofPred_eq, this.2]; exact h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := hA_val ω h1
      exact ⟨h1, by rw [Set.mem_ofPred_eq, ← this.2]; exact h3⟩
  have e2 : E ∩ Dd ∩ {ω | x + B t ω ∈ Neg.neg ⁻¹' G} =
      A ∩ {ω | τ ω ≠ ⊤} ∩
        {ω | B ((τ ω).untopD 0 + S ω) ω - B ((τ ω).untopD 0) ω ∈ Neg.neg ⁻¹' G} := by
    ext ω; constructor
    · rintro ⟨h1, h2⟩
      have := hA_val ω h1
      exact ⟨⟨h1, this.1⟩, by rw [Set.mem_ofPred_eq, this.2]; exact h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := hA_val ω h1
      exact ⟨h1, by rw [Set.mem_ofPred_eq, ← this.2]; exact h3⟩
  have e3 : E ∩ Dd ∩ {ω | x + B t ω ∈ Neg.neg ⁻¹' G} = E ∩ {ω | x + B t ω ∈ Neg.neg ⁻¹' G} := by
    ext ω; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      have h3' : 0 < -(x + B t ω) := hGp h3
      exact exists_hit_of_neg (hc ω) hut.le (hEa ω h1) (by linarith)
  rw [e1, ← key, ← e2, e3]

/-- Splitting `E` along alive/dead. -/
lemma alive_iff_not_dead (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) {u t : ℝ≥0} {E : Set Ω}
    (hEa : ∀ ω ∈ E, ∀ v ≤ u, 0 < x + B v ω) {ω : Ω} (hω : ω ∈ E) :
    (∀ v ≤ t, 0 < x + B v ω) ↔ ¬ hitLE B (-x) u ω ≤ t := by
  rw [hitLE_le_coe_iff (hc ω) u t]
  push_neg
  constructor
  · intro h v hv1 hv2
    have := h v hv2
    linarith
  · intro h v hv
    by_cases hvu : v ≤ u
    · exact hEa ω hω v hvu
    · have := h v (not_le.1 hvu).le hv
      linarith

theorem reflection_killed (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) {u t : ℝ≥0} (hut : u < t) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B hm u] E) (hEa : ∀ ω ∈ E, ∀ v ≤ u, 0 < x + B v ω)
    {G : Set ℝ} (hG : MeasurableSet G) (hGp : G ⊆ Set.Ioi 0) :
    P (E ∩ {ω | ∀ v ≤ t, 0 < x + B v ω} ∩ {ω | x + B t ω ∈ G}) =
      ∫⁻ ω in E, (∫⁻ y in G, ENNReal.ofReal (killedDens (t - u) (x + B u ω) y)) ∂P := by
  have hle : ∀ v, Filtration.natural B hm v ≤ ‹MeasurableSpace Ω› := fun v => (Filtration.natural B hm).le v
  have hEm : MeasurableSet E := hle u _ hE
  have hBm : ∀ v, Measurable (B v) := fun v => (hm v).measurable
  have hs0 : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  have hus : u + (t - u) = t := add_tsub_cancel_of_le hut.le
  have hτ := isStoppingTime_hitLE_const hm hc (-x) u
  have hDdm : MeasurableSet {ω | hitLE B (-x) u ω ≤ t} := hle t _ (hτ.measurableSet_le t)
  have hXt : Measurable fun ω => x + B t ω := (hBm t).const_add x
  have hG' : MeasurableSet (Neg.neg ⁻¹' G) := measurable_neg hG
  have step_tot : ∀ H : Set ℝ, MeasurableSet H →
      P (E ∩ {ω | x + B t ω ∈ H}) = ∫⁻ ω in E, gaussianReal (x + B u ω) (t - u) H ∂P := by
    intro H hH
    have := measure_inter_add_incr hB.toIsPreBrownianReal hm u (t - u) x hE hH
    rwa [hus] at this
  have hrefl := reflection_dead hB hm hc x hut hE (fun ω hω => hEa ω hω u le_rfl) hG hGp
  have hsplit : P (E ∩ {ω | x + B t ω ∈ G}) =
      P (E ∩ {ω | ∀ v ≤ t, 0 < x + B v ω} ∩ {ω | x + B t ω ∈ G}) +
        P (E ∩ {ω | hitLE B (-x) u ω ≤ t} ∩ {ω | x + B t ω ∈ G}) := by
    rw [← measure_union]
    · congr 1
      ext ω; constructor
      · rintro ⟨h1, h2⟩
        by_cases hd : hitLE B (-x) u ω ≤ t
        · exact Or.inr ⟨⟨h1, hd⟩, h2⟩
        · exact Or.inl ⟨⟨h1, (alive_iff_not_dead hc x hEa h1).2 hd⟩, h2⟩
      · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
    · refine Set.disjoint_left.2 ?_
      rintro ω ⟨⟨h1, h2⟩, _⟩ ⟨⟨_, h3⟩, _⟩
      exact ((alive_iff_not_dead hc x hEa h1).1 h2) h3
    · exact ((hEm.inter hDdm).inter (hXt hG))
  have hdens : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (killedDens (t - u) q.1 q.2) := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [killedDens, gaussianPDFReal_def]
    fun_prop
  have hKm : Measurable fun ω => ∫⁻ y in G, ENNReal.ofReal (killedDens (t - u) (x + B u ω) y) := by
    have hg : Measurable fun q : Ω × ℝ => (x + B u q.1, q.2) :=
      Measurable.prodMk (((hBm u).const_add x).comp measurable_fst) measurable_snd
    exact (hdens.comp hg).lintegral_prod_right' (ν := volume.restrict G)
  have hpt : ∀ ω ∈ E, gaussianReal (x + B u ω) (t - u) G =
      (∫⁻ y in G, ENNReal.ofReal (killedDens (t - u) (x + B u ω) y)) +
        gaussianReal (x + B u ω) (t - u) (Neg.neg ⁻¹' G) := fun ω hω =>
    gaussianReal_eq_killed_add (by simpa using hEa ω hω u le_rfl) hs0 hG hGp
  have h1 := step_tot G hG
  have h2 := step_tot _ hG'
  rw [setLIntegral_congr_fun hEm hpt, lintegral_add_left hKm, ← h2, ← hrefl] at h1
  rw [hsplit] at h1
  have hfin : P (E ∩ {ω | hitLE B (-x) u ω ≤ t} ∩ {ω | x + B t ω ∈ G}) ≠ ⊤ := measure_ne_top _ _
  rw [add_comm (∫⁻ ω in E, _ ∂P), add_comm (P (E ∩ _ ∩ _))] at h1
  exact (ENNReal.add_right_inj hfin).1 h1

end Reflection

end

end BipolarBusemann.Infrastructure.Brownian
