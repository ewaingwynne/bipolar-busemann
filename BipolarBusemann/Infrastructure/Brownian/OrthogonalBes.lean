module

public import BipolarBusemann.Infrastructure.Brownian.BesFeller

/-!
# The orthogonal coordinate under the Doob transform (B5)

Packet IP2, part B5.  The Doob weight `X_{t_k} 1{τ₀ > t_k}` of killed Brownian motion `X = x + B` depends
on `B` only, so under the transformed law an independent Brownian motion `B'` stays an independent
Brownian motion:

* `lintegral_indep_comp`: Fubini for a pair `(f, h)` independent of `V`;
* `map_fdd_eq`: two pre-Brownian motions have the same finite-dimensional laws;
* `orthogonal_doob_fdd`: for `x > 0` and real `ρ, c`,
  `E[Φ((Xₜᵢ, ρ Xₜᵢ + c B'ₜᵢ)ᵢ) · X_{t_k} 1{τ₀ > t_k}] = x · E[Φ((Aₜᵢ, ρ Aₜᵢ + c B''ₜᵢ)ᵢ)]`,
  where `A = ‖x e₁ + W‖` is BES(3) from `x` and `B''` is a Brownian motion independent of the triple `W`.
  With `c = √(1-ρ²)` the right side is the finite-dimensional law of the process
  `(A, ρ A + √(1-ρ²) B'')` of the frozen `conditionedLimitPath` (there started from `x = 0`).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- Fubini for an independent pair: the weight `h` and the vector `f` are independent of `V`. -/
lemma lintegral_indep_comp {Ω β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace β] [MeasurableSpace γ] {f : Ω → β} {h : Ω → ℝ≥0∞}
    {V : Ω → γ} (hf : Measurable f) (hh : Measurable h) (hV : Measurable V)
    (hind : IndepFun (fun ω => (f ω, h ω)) V P) {Ψ : β → γ → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ)) :
    ∫⁻ ω, h ω * Ψ (f ω) (V ω) ∂P = ∫⁻ v, (∫⁻ ω, h ω * Ψ (f ω) v ∂P) ∂(P.map V) := by
  have hfh : Measurable fun ω => (f ω, h ω) := hf.prodMk hh
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hfh.aemeasurable hV.aemeasurable).1 hind
  set G : (β × ℝ≥0∞) × γ → ℝ≥0∞ := fun q => q.1.2 * Ψ q.1.1 q.2 with hG
  have hGm : Measurable G := by
    refine (measurable_snd.comp measurable_fst).mul ?_
    exact hΨ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e1 : ∫⁻ ω, h ω * Ψ (f ω) (V ω) ∂P = ∫⁻ q, G q ∂(P.map fun ω => ((f ω, h ω), V ω)) := by
    rw [lintegral_map hGm (hfh.prodMk hV)]
  rw [e1, hprod, lintegral_prod _ hGm.aemeasurable]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun v => ?_
    exact lintegral_map (f := fun a : β × ℝ≥0∞ => G (a, v)) (hGm.comp (measurable_id.prodMk measurable_const)) hfh
  · exact hGm.aemeasurable.comp_aemeasurable (by fun_prop)

/-- Two pre-Brownian motions have the same finite-dimensional laws. -/
lemma map_fdd_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hB' : IsPreBrownianReal B' P') (hm : ∀ t, Measurable (B t)) (hm' : ∀ t, Measurable (B' t))
    (k : ℕ) (t : Fin k → ℝ≥0) :
    P.map (fun ω i => B (t i) ω) = P'.map (fun ω i => B' (t i) ω) := by
  classical
  set I : Finset ℝ≥0 := Finset.univ.image t with hI
  set g : (I → ℝ) → (Fin k → ℝ) := fun f i => f ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    with hg
  have hgm : Measurable g := by fun_prop
  have e1 : (fun ω i => B (t i) ω) = g ∘ fun ω => I.restrict (B · ω) := rfl
  have e2 : (fun ω i => B' (t i) ω) = g ∘ fun ω => I.restrict (B' · ω) := rfl
  have hr : Measurable fun ω => I.restrict (B · ω) := measurable_pi_iff.2 fun i => hm _
  have hr' : Measurable fun ω => I.restrict (B' · ω) := measurable_pi_iff.2 fun i => hm' _
  rw [e1, e2, ← Measure.map_map hgm hr, ← Measure.map_map hgm hr', (hB.hasLaw I).map_eq,
    (hB'.hasLaw I).map_eq]

/-- **B5: the orthogonal coordinate.**  Let `B` be a Brownian motion (continuous paths) and `B'` an
independent Brownian motion on `Ω`; let `W` be a Brownian triple and `B''` an independent Brownian motion
on `Ω'`.  For `x > 0`, `ρ c : ℝ` (in the application `c = √(1-ρ²)`), `0 < t₀ < ⋯ < t_k` and `Φ ≥ 0`
measurable on `(ℝ × ℝ)^{k+1}`,
`E[Φ((X_{tᵢ}, ρ X_{tᵢ} + c B'_{tᵢ})ᵢ) · X_{t_k} 1{τ₀ > t_k}] =
  x · E[Φ((A_{tᵢ}, ρ A_{tᵢ} + c B''_{tᵢ})ᵢ)]`, with `X = x + B` and `A = ‖x e₁ + W‖`.
So the weight, which depends on `B` only, leaves `B'` an independent Brownian motion. -/
theorem orthogonal_doob_fdd {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B B' : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (hB' : IsPreBrownianReal B' P) (hm' : ∀ t, Measurable (B' t))
    (hindep : IndepFun (fun ω t => B t ω) (fun ω t => B' t ω) P)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Fin 3 → ℝ≥0 → Ω' → ℝ} {B'' : ℝ≥0 → Ω' → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P') (hind : iIndepFun (fun i ω t => W i t ω) P')
    (hmW : ∀ i t, Measurable (W i t)) (hB'' : IsPreBrownianReal B'' P')
    (hm'' : ∀ t, Measurable (B'' t))
    (hindep' : IndepFun (fun ω i t => W i t ω) (fun ω t => B'' t ω) P')
    {x : ℝ} (hx : 0 < x) (ρ c : ℝ) (k : ℕ) (t : Fin (k + 1) → ℝ≥0) (ht : StrictMono t)
    (ht0 : ∀ i, 0 < t i) (Φ : (Fin (k + 1) → ℝ × ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω in {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE B (-x) 0 ω},
        Φ (fun i => (x + B (t i) ω, ρ * (x + B (t i) ω) + c * B' (t i) ω)) *
          ENNReal.ofReal (x + B (t (Fin.last k)) ω) ∂P =
      ENNReal.ofReal x * ∫⁻ ω', Φ (fun i => (besProcess W x (t i) ω',
        ρ * besProcess W x (t i) ω' + c * B'' (t i) ω')) ∂P' := by
  classical
  set Ψ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun u v =>
    Φ (fun i => (u i, ρ * u i + c * v i)) with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) := by
    refine hΦ.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  set S : Set Ω := {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE B (-x) 0 ω} with hS
  have hSF : MeasurableSet[Filtration.natural B hm (t (Fin.last k))] S := by
    have : S = {ω | ∀ v ≤ t (Fin.last k), 0 < x + B v ω} := by
      ext ω; simp only [hS, Set.mem_setOf_eq]; rw [alive_iff_tau hc]
    rw [this]; exact aliveSet_measurable hm hc x _
  have hSm : MeasurableSet S := (Filtration.natural B hm).le _ _ hSF
  set h : Ω → ℝ≥0∞ := S.indicator fun ω => ENNReal.ofReal (x + B (t (Fin.last k)) ω) with hh
  set U : Ω → Fin (k + 1) → ℝ := fun ω i => x + B (t i) ω with hU
  set V : Ω → Fin (k + 1) → ℝ := fun ω i => B' (t i) ω with hV
  have hBm : ∀ s, Measurable (B s) := fun s => (hm s).measurable
  have hUm : Measurable U := measurable_pi_iff.2 fun i => (hBm _).const_add x
  have hVm : Measurable V := measurable_pi_iff.2 fun i => hm' _
  have hhm : Measurable h := (((hBm _).const_add x).ennreal_ofReal).indicator hSm
  -- independence of `(U, h)` and `V`
  have hind1 : IndepFun (fun ω => (U ω, h ω)) V P := by
    set pB : Ω → ℝ≥0 → ℝ := fun ω t => B t ω with hpB
    set pB' : Ω → ℝ≥0 → ℝ := fun ω t => B' t ω with hpB'
    have hnat : ∀ s, Filtration.natural B hm s ≤ MeasurableSpace.comap pB inferInstance := by
      intro s
      refine iSup_le fun j => iSup_le fun _ => ?_
      rw [← measurable_iff_comap_le]
      exact (measurable_pi_apply j).comp (comap_measurable pB)
    set m1 : MeasurableSpace Ω := MeasurableSpace.comap pB inferInstance with hm1
    set m2 : MeasurableSpace Ω := MeasurableSpace.comap pB' inferInstance with hm2
    have hpB : Measurable[m1] pB := comap_measurable pB
    have hpB' : Measurable[m2] pB' := comap_measurable pB'
    have hGU : Measurable fun p : ℝ≥0 → ℝ => fun i : Fin (k + 1) => x + p (t i) := by fun_prop
    have hGh : Measurable fun p : ℝ≥0 → ℝ => ENNReal.ofReal (x + p (t (Fin.last k))) := by fun_prop
    have hU1 : Measurable[m1] U := Measurable.comp (mα := m1) hGU hpB
    have hh1 : Measurable[m1] fun ω => ENNReal.ofReal (x + B (t (Fin.last k)) ω) :=
      @Measurable.comp Ω (ℝ≥0 → ℝ) ℝ≥0∞ m1 _ _ _ _ hGh hpB
    have hSc : MeasurableSet[m1] S := hnat _ _ hSF
    have h1 : Measurable[m1] fun ω => (U ω, h ω) :=
      hU1.prodMk (hh1.indicator hSc)
    have hGV : Measurable fun p : ℝ≥0 → ℝ => p := measurable_id
    have h2 : Measurable[m2] V :=
      Measurable.comp (mα := m2) (by fun_prop : Measurable fun p : ℝ≥0 → ℝ => fun i : Fin (k + 1) => p (t i)) hpB'
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep
      ((measurable_iff_comap_le.1 h2))) ((measurable_iff_comap_le.1 h1))
  have key := lintegral_indep_comp hUm hhm hVm hind1 hΨm
  -- the left-hand side as `∫ h * Ψ (U, V)`
  have hL : ∫⁻ ω in S, Φ (fun i => (x + B (t i) ω, ρ * (x + B (t i) ω) + c * B' (t i) ω)) *
        ENNReal.ofReal (x + B (t (Fin.last k)) ω) ∂P = ∫⁻ ω, h ω * Ψ (U ω) (V ω) ∂P := by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ S
    · simp [hh, hΨ, hU, hV, Set.indicator_of_mem hω, mul_comm]
    · simp [hh, Set.indicator_of_notMem hω]
  have hinner : ∀ v : Fin (k + 1) → ℝ, ∫⁻ ω, h ω * Ψ (U ω) v ∂P =
      ENNReal.ofReal x * ∫⁻ ω', Ψ (fun i => besProcess W x (t i) ω') v ∂P' := by
    intro v
    have hGm : Measurable fun u : Fin (k + 1) → ℝ => Ψ u v :=
      hΨm.comp (measurable_id.prodMk measurable_const)
    have := doob_fdd hB hm hc hW hind hmW hx k t ht ht0 (fun u => Ψ u v) hGm
    rw [← this, ← lintegral_indicator hSm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ S
    · simp [hh, hU, Set.indicator_of_mem hω, mul_comm]
    · simp [hh, Set.indicator_of_notMem hω]
  -- the right-hand side
  set A : Ω' → Fin (k + 1) → ℝ := fun ω' i => besProcess W x (t i) ω' with hA
  set V'' : Ω' → Fin (k + 1) → ℝ := fun ω' i => B'' (t i) ω' with hV''
  have hAm : Measurable A := measurable_pi_iff.2 fun i => by
    show Measurable fun ω' => Real.sqrt (∑ j : Fin 3, (axisVec x j + W j (t i) ω') ^ 2)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ =>
      (((hmW j _).const_add _).pow_const 2))
  have hV''m : Measurable V'' := measurable_pi_iff.2 fun i => hm'' _
  have hφ : Measurable fun (p : Fin 3 → ℝ≥0 → ℝ) =>
      ((fun i : Fin (k + 1) => Real.sqrt (∑ j : Fin 3, (axisVec x j + p j (t i)) ^ 2)), (1 : ℝ≥0∞)) := by
    refine Measurable.prodMk ?_ measurable_const
    refine measurable_pi_iff.2 fun i => ?_
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ => by fun_prop)
  have hψ : Measurable fun (q : ℝ≥0 → ℝ) (i : Fin (k + 1)) => q (t i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (t i)
  have hind2 : IndepFun (fun ω' => (A ω', (1 : ℝ≥0∞))) V'' P' :=
    hindep'.comp hφ hψ
  have key2 := lintegral_indep_comp (P := P') hAm measurable_const hV''m hind2 hΨm
  have hR : ∫⁻ ω', Φ (fun i => (besProcess W x (t i) ω',
        ρ * besProcess W x (t i) ω' + c * B'' (t i) ω')) ∂P' =
      ∫⁻ ω', (fun _ => (1 : ℝ≥0∞)) ω' * Ψ (A ω') (V'' ω') ∂P' := by
    simp [hΨ, hA, hV'']
  rw [hL, key]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hR, key2]
  have hfdd : P.map V = P'.map V'' := map_fdd_eq hB' hB'' hm' hm'' (k + 1) t
  rw [hfdd]
  simp only [one_mul]
  rfl

end

end BipolarBusemann.Infrastructure.Brownian
