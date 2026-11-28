module

public import BipolarBusemann.Infrastructure.Brownian.Reflection
public import BipolarBusemann.Infrastructure.Brownian.FddMarkov

/-!
# Brownian motion killed at `0`: kernel, Markov property, finite-dimensional distributions

Packet IP2, part B1.  `killedKernel s` is the sub-Markov kernel with density
`p⁰_s(a, y) = g_s(y - a) - g_s(y + a)` on `(0, ∞)`.  For a Brownian motion `B` with continuous paths and
`x > 0`:

* `killed_marginal`: `P[τ₀ > t, x + B_t ∈ G] = ∫_G p⁰_t(x, y) dy` (reflection principle);
* `killed_step`: one-step Markov property of the killed process (`killedProcess`, cemetery value `0`);
* `killedProcess_fdd`, `killed_fdd`: the finite-dimensional distributions of killed Brownian motion are
  the iterated `p⁰` kernels (`iterInt killedKernel`), by the simple Markov property at fixed times.

Here `τ₀ = hitLE B (-x) 0` is the first time `x + B ≤ 0`; for continuous paths with `x + B_0 > 0` it is the
hitting time of `0`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

/-- The sub-Markov kernel of Brownian motion killed at `0`: density `p⁰_s(a, y)` on `(0, ∞)`. -/
noncomputable def killedKernel (s : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume.restrict (Set.Ioi (0 : ℝ))))
    fun a y => ENNReal.ofReal (killedDens s a y)

lemma measurable_killedDens (s : ℝ≥0) :
    Measurable fun q : ℝ × ℝ => ENNReal.ofReal (killedDens s q.1 q.2) := by
  refine ENNReal.measurable_ofReal.comp ?_
  simp only [killedDens, gaussianPDFReal_def]
  fun_prop

instance (s : ℝ≥0) : IsSFiniteKernel (killedKernel s) := by
  unfold killedKernel
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

lemma killedKernel_apply (s : ℝ≥0) (a : ℝ) {G : Set ℝ} (hG : MeasurableSet G) :
    killedKernel s a G = ∫⁻ y in G ∩ Set.Ioi 0, ENNReal.ofReal (killedDens s a y) := by
  unfold killedKernel
  rw [Kernel.withDensity_apply' _ (measurable_killedDens s) a G, Kernel.const_apply,
    Measure.restrict_restrict hG]

lemma killedKernel_apply_of_subset (s : ℝ≥0) (a : ℝ) {G : Set ℝ} (hG : MeasurableSet G)
    (hGp : G ⊆ Set.Ioi 0) :
    killedKernel s a G = ∫⁻ y in G, ENNReal.ofReal (killedDens s a y) := by
  rw [killedKernel_apply s a hG, Set.inter_eq_left.2 hGp]

lemma killedKernel_compl (s : ℝ≥0) (a : ℝ) : killedKernel s a (Set.Ioi 0)ᶜ = 0 := by
  rw [killedKernel_apply s a measurableSet_Ioi.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

lemma killedDens_zero_left (s : ℝ≥0) (y : ℝ) : killedDens s 0 y = 0 := by
  simp [killedDens]

lemma killedKernel_zero (s : ℝ≥0) {G : Set ℝ} (hG : MeasurableSet G) : killedKernel s 0 G = 0 := by
  rw [killedKernel_apply s 0 hG]
  simp [killedDens_zero_left]

/-- Brownian motion from `x`, killed when it first reaches `0` (the cemetery value is `0`). -/
noncomputable def killedProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  open Classical in
  if ∀ v ≤ t, 0 < x + B v ω then x + B t ω else 0

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma aliveSet_measurable (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) (t : ℝ≥0) :
    MeasurableSet[Filtration.natural B hm t] {ω | ∀ v ≤ t, 0 < x + B v ω} := by
  have hτ := isStoppingTime_hitLE_const hm hc (-x) 0
  · 
    have : {ω | ∀ v ≤ t, 0 < x + B v ω} = {ω | hitLE B (-x) 0 ω ≤ t}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hitLE_le_coe_iff (hc ω) 0 t]
      constructor
      · rintro h ⟨v, _, hv, hB⟩; have := h v hv; linarith
      · intro h v hv
        by_contra hneg
        exact h ⟨v, by simp, hv, by linarith [not_lt.1 hneg]⟩
    rw [this]
    exact (hτ.measurableSet_le t).compl

lemma killedProcess_measurable (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) (t : ℝ≥0) :
    Measurable[Filtration.natural B hm t] (killedProcess B x t) := by
  have hset := aliveSet_measurable hm hc x t
  have hBt : Measurable[Filtration.natural B hm t] (B t) :=
    (Filtration.stronglyAdapted_natural hm t).measurable
  unfold killedProcess
  exact Measurable.ite hset (hBt.const_add x) measurable_const

variable [IsProbabilityMeasure P]

lemma killedProcess_of_alive {x : ℝ} {t : ℝ≥0} {ω : Ω} (h : ∀ v ≤ t, 0 < x + B v ω) :
    killedProcess B x t ω = x + B t ω := by
  unfold killedProcess; rw [if_pos h]

lemma killedProcess_of_dead {x : ℝ} {t : ℝ≥0} {ω : Ω} (h : ¬ ∀ v ≤ t, 0 < x + B v ω) :
    killedProcess B x t ω = 0 := by
  unfold killedProcess; rw [if_neg h]

/-- **One-step Markov property of killed Brownian motion.** -/
theorem killed_step (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) {u t : ℝ≥0} (hut : u < t) {E : Set Ω}
    (hE : MeasurableSet[Filtration.natural B hm u] E) {G : Set ℝ} (hG : MeasurableSet G)
    (hGp : G ⊆ Set.Ioi 0) :
    P (E ∩ killedProcess B x t ⁻¹' G) =
      ∫⁻ ω in E, killedKernel (t - u) (killedProcess B x u ω) G ∂P := by
  have hle : ∀ v, Filtration.natural B hm v ≤ ‹MeasurableSpace Ω› :=
    fun v => (Filtration.natural B hm).le v
  set Al : Set Ω := {ω | ∀ v ≤ u, 0 < x + B v ω} with hAl
  have hAlF : MeasurableSet[Filtration.natural B hm u] Al := aliveSet_measurable hm hc x u
  set E1 := E ∩ Al with hE1
  set E0 := E ∩ Alᶜ with hE0
  have hE1F : MeasurableSet[Filtration.natural B hm u] E1 := hE.inter hAlF
  have hE1m : MeasurableSet E1 := hle u _ hE1F
  have hE0m : MeasurableSet E0 := hle u _ (hE.inter hAlF.compl)
  have hEeq : E = E1 ∪ E0 := by
    ext ω; simp only [hE1, hE0, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint E1 E0 := by
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
  have hproc_meas : Measurable (killedProcess B x t) :=
    (killedProcess_measurable hm hc x t).mono (hle t) le_rfl
  have hg : MeasurableSet (killedProcess B x t ⁻¹' G) := hproc_meas hG
  -- LHS
  have hL0 : P (E0 ∩ killedProcess B x t ⁻¹' G) = 0 := by
    have : E0 ∩ killedProcess B x t ⁻¹' G = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hω⟩ hGω
      have hd : ¬ ∀ v ≤ t, 0 < x + B v ω := fun h => hω fun v hv => h v (hv.trans hut.le)
      rw [killedProcess_of_dead hd] at hGω
      exact absurd (hGp hGω) (by simp)
    rw [this]; exact measure_empty
  have hL1 : P (E1 ∩ killedProcess B x t ⁻¹' G) =
      ∫⁻ ω in E1, (∫⁻ y in G, ENNReal.ofReal (killedDens (t - u) (x + B u ω) y)) ∂P := by
    rw [← reflection_killed hB hm hc x hut hE1F (fun ω hω => hω.2) hG hGp]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hal : ∀ v ≤ t, 0 < x + B v ω
      · rw [killedProcess_of_alive hal] at h2
        exact ⟨⟨h1, hal⟩, h2⟩
      · rw [killedProcess_of_dead hal] at h2
        exact absurd (hGp h2) (by simp)
    · rintro ⟨⟨h1, hal⟩, h2⟩
      exact ⟨h1, by rw [killedProcess_of_alive hal]; exact h2⟩
  -- RHS
  have hR1 : ∫⁻ ω in E1, killedKernel (t - u) (killedProcess B x u ω) G ∂P =
      ∫⁻ ω in E1, (∫⁻ y in G, ENNReal.ofReal (killedDens (t - u) (x + B u ω) y)) ∂P := by
    refine setLIntegral_congr_fun hE1m fun ω hω => ?_
    rw [killedProcess_of_alive hω.2, killedKernel_apply_of_subset _ _ hG hGp]
  have hR0 : ∫⁻ ω in E0, killedKernel (t - u) (killedProcess B x u ω) G ∂P = 0 := by
    rw [setLIntegral_congr_fun hE0m (g := fun _ => 0)]
    · simp
    · intro ω hω
      show killedKernel (t - u) (killedProcess B x u ω) G = 0
      rw [killedProcess_of_dead hω.2, killedKernel_zero _ hG]
  have hRm : Measurable fun ω => killedKernel (t - u) (killedProcess B x u ω) G := by
    have hpm : Measurable (killedProcess B x u) := (killedProcess_measurable hm hc x u).mono (hle u) le_rfl
    exact (Kernel.measurable_coe _ hG).comp hpm
  rw [hEeq, Set.union_inter_distrib_right, measure_union (hdisj.mono inter_subset_left inter_subset_left) (hE0m.inter hg),
    lintegral_union hE0m hdisj, hL0, hR0, hL1, hR1]

lemma alive_iff_tau (hc : ∀ ω, Continuous (B · ω)) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    (∀ v ≤ t, 0 < x + B v ω) ↔ (t : WithTop ℝ≥0) < hitLE B (-x) 0 ω := by
  rw [← not_le, hitLE_le_coe_iff (hc ω) 0 t]
  constructor
  · rintro h ⟨v, _, hv, hB⟩; have := h v hv; linarith
  · intro h v hv
    by_contra hneg
    exact h ⟨v, by simp, hv, by linarith [not_lt.1 hneg]⟩

/-- **Finite-dimensional distributions of killed Brownian motion** (cemetery form). -/
theorem killedProcess_fdd (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {x : ℝ} (hx : 0 < x) (k : ℕ) (t : Fin k → ℝ≥0)
    (ht : StrictMono t) (ht0 : ∀ i, 0 < t i) (Φ : (Fin k → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω in {ω | ∀ i, killedProcess B x (t i) ω ∈ Set.Ioi 0},
        Φ (fun i => killedProcess B x (t i) ω) ∂P = iterInt killedKernel x k t Φ := by
  refine lintegral_fdd (m := fun v => Filtration.natural B hm v)
    (fun v => (Filtration.natural B hm).le v) (fun a b h => (Filtration.natural B hm).mono h)
    (X := killedProcess B x) (fun v => killedProcess_measurable hm hc x v) ?_ killedKernel
    measurableSet_Ioi killedKernel_compl
    (fun u t hut E hE G hG hGp => killed_step hB hm hc x hut hE hG hGp) k t ht ht0 Φ hΦ
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  have : ∀ v ≤ (0 : ℝ≥0), 0 < x + B v ω := by
    intro v hv
    have : v = 0 := le_antisymm hv bot_le
    subst this; simp [hω, hx]
  rw [killedProcess_of_alive this]; simp [hω]

/-- **B1, multi-time form**: the finite-dimensional distributions of `x + B` on the event
`τ₀ > t_k` (`τ₀` the first time `x + B ≤ 0`) are the iterated `p⁰` kernels. -/
theorem killed_fdd (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {x : ℝ} (hx : 0 < x) (k : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ht : StrictMono t) (ht0 : ∀ i, 0 < t i) (Φ : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω in {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE B (-x) 0 ω},
        Φ (fun i => x + B (t i) ω) ∂P = iterInt killedKernel x (k + 1) t Φ := by
  rw [← killedProcess_fdd hB hm hc hx (k + 1) t ht ht0 Φ hΦ]
  have hset : {ω | ∀ i, killedProcess B x (t i) ω ∈ Set.Ioi 0} =
      {ω | (t (Fin.last k) : WithTop ℝ≥0) < hitLE B (-x) 0 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ← alive_iff_tau hc]
    constructor
    · intro h
      by_contra hal
      have := h (Fin.last k)
      rw [killedProcess_of_dead hal] at this
      exact lt_irrefl _ this
    · intro hal i
      have hal' : ∀ v ≤ t i, 0 < x + B v ω := fun v hv => hal v (hv.trans (ht.monotone (Fin.le_last i)))
      rw [killedProcess_of_alive hal']
      exact hal' _ le_rfl
  rw [← hset]
  have hmeas : MeasurableSet {ω | ∀ i, killedProcess B x (t i) ω ∈ Set.Ioi 0} := by
    have : ∀ i, MeasurableSet {ω | killedProcess B x (t i) ω ∈ Set.Ioi 0} := fun i =>
      ((killedProcess_measurable hm hc x (t i)).mono ((Filtration.natural B hm).le _) le_rfl)
        measurableSet_Ioi
    simpa [Set.setOf_forall] using MeasurableSet.iInter this
  refine setLIntegral_congr_fun hmeas fun ω hω => ?_
  have : ∀ i, killedProcess B x (t i) ω = x + B (t i) ω := fun i => by
    have hω' := hω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hω'
    have hal : ∀ v ≤ t i, 0 < x + B v ω := by
      by_contra hn
      have := hω' i
      rw [killedProcess_of_dead hn] at this
      exact lt_irrefl _ this
    exact killedProcess_of_alive hal
  simp only [this]

/-- **B1, one-time form (reflection principle)**: for `x > 0`, `t > 0` and Borel `G ⊆ (0,∞)`,
`P[τ₀ > t, x + B_t ∈ G] = ∫_G p⁰_t(x, y) dy`. -/
theorem killed_marginal (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t) {G : Set ℝ}
    (hG : MeasurableSet G) (hGp : G ⊆ Set.Ioi 0) :
    P ({ω | (t : WithTop ℝ≥0) < hitLE B (-x) 0 ω} ∩ {ω | x + B t ω ∈ G}) =
      ∫⁻ y in G, ENNReal.ofReal (killedDens t x y) := by
  have h := killed_step hB hm hc x ht (E := Set.univ) MeasurableSet.univ hG hGp
  rw [tsub_zero] at h
  have e : (Set.univ ∩ killedProcess B x t ⁻¹' G) =
      {ω | (t : WithTop ℝ≥0) < hitLE B (-x) 0 ω} ∩ {ω | x + B t ω ∈ G} := by
    ext ω
    simp only [Set.univ_inter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ← alive_iff_tau hc]
    constructor
    · intro h2
      by_cases hal : ∀ v ≤ t, 0 < x + B v ω
      · rw [killedProcess_of_alive hal] at h2; exact ⟨hal, h2⟩
      · rw [killedProcess_of_dead hal] at h2; exact absurd (hGp h2) (by simp)
    · rintro ⟨hal, h2⟩; rw [killedProcess_of_alive hal]; exact h2
  rw [e] at h
  rw [h]
  have h0 : ∀ᵐ ω ∂P, killedProcess B x 0 ω = x := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    have : ∀ v ≤ (0 : ℝ≥0), 0 < x + B v ω := by
      intro v hv
      have : v = 0 := le_antisymm hv bot_le
      subst this; simp [hω, hx]
    rw [killedProcess_of_alive this]; simp [hω]
  rw [setLIntegral_univ, lintegral_congr_ae (g := fun _ => killedKernel t x G)
    (h0.mono fun ω hω => by rw [hω]), lintegral_const, measure_univ, mul_one,
    killedKernel_apply_of_subset _ _ hG hGp]

end

end BipolarBusemann.Infrastructure.Brownian
