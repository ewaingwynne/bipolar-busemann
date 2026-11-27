/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Drift
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Adapted

/-!
# The coordinate filtration and the one-step Markov property of `P̂ₓ` in conditional-expectation form

`coordFiltration α` is the filtration `ℱ n = σ(ω₀, …, ω_{n-1})` on `ℕ → α`.  For `g : α → ℝ`
integrable against `q`, the conditional expectation of `g (ω n)` given `ℱ n` under `P̂ₓ` is
`φ_g(level n ω)` with `φ_g(l) = ∫ g d(q̂ l)` and `level n ω = x + L_n(ω)` (`condExp_step`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

section Filt

variable {α : Type*} [MeasurableSpace α]

/-- The restriction of a sequence to its first `n` coordinates. -/
def restr (n : ℕ) (ω : ℕ → α) : Fin n → α := fun i => ω i

theorem measurable_restr (n : ℕ) : Measurable (restr (α := α) n) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

/-- The coordinate filtration `ℱ n = σ(ω₀, …, ω_{n-1})`. -/
def coordFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (restr (α := α) n) inferInstance
  mono' := by
    intro m n hmn
    have : restr (α := α) m = (fun w : Fin n → α => fun i : Fin m => w (Fin.castLE hmn i)) ∘
        restr n := by
      funext ω i; rfl
    show MeasurableSpace.comap (restr (α := α) m) inferInstance ≤
      MeasurableSpace.comap (restr (α := α) n) inferInstance
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_pi_iff.2 fun i => measurable_pi_apply _).comap_le
  le' n := (measurable_restr n).comap_le

theorem coordFiltration_apply (n : ℕ) :
    (coordFiltration α) n = MeasurableSpace.comap (restr (α := α) n) inferInstance := rfl

theorem measurable_restr_coord (n : ℕ) :
    Measurable[(coordFiltration α) n] (restr (α := α) n) := by
  rw [coordFiltration_apply]; exact comap_measurable (restr (α := α) n)

theorem measurableSet_of_coord {n : ℕ} {S : Set (ℕ → α)}
    (h : MeasurableSet[(coordFiltration α) n] S) : MeasurableSet S :=
  (coordFiltration α).le n _ h

end Filt

section Filt2

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

theorem measurableSet_coord_iff (n : ℕ) (S : Set (ℕ → α)) :
    MeasurableSet[(coordFiltration α) n] S ↔ ∃ T : Set (Fin n → α), S = restr n ⁻¹' T := by
  rw [coordFiltration_apply]
  constructor
  · rintro ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T, (Set.to_countable T).measurableSet, rfl⟩

theorem stronglyMeasurable_restr_comp (n : ℕ) (Φ : (Fin n → α) → ℝ) :
    StronglyMeasurable[(coordFiltration α) n] (fun ω => Φ (restr n ω)) :=
  ((measurable_of_countable Φ).comp (measurable_restr_coord n)).stronglyMeasurable

/-- Words occurring in a set `S` of the `n`-th σ-algebra: `S` is the union of their cylinders. -/
theorem coord_eq_iUnion_cylW {n : ℕ} {S : Set (ℕ → α)}
    (h : MeasurableSet[(coordFiltration α) n] S) :
    ∃ T : Set (Fin n → α), S = ⋃ w : T, cylW (w : Fin n → α) := by
  obtain ⟨T, rfl⟩ := (measurableSet_coord_iff n S).1 h
  refine ⟨T, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, cylW, Set.mem_setOf_eq]
  constructor
  · intro hT; exact ⟨⟨restr n ω, hT⟩, fun i => rfl⟩
  · rintro ⟨⟨w, hw⟩, hωw⟩
    have : restr n ω = w := funext hωw
    rw [this]; exact hw

/-- The coordinates read off a word agree with the words' cylinders: disjointness. -/
theorem pairwise_disjoint_cylW_subtype {n : ℕ} (T : Set (Fin n → α)) :
    Pairwise (Function.onFun Disjoint fun w : T => cylW (w : Fin n → α)) := fun w w' hne =>
  pairwise_disjoint_cylW n (fun h => hne (Subtype.ext h))

/-- A measure on `ℕ → α` splits over the word cylinders of length `n`. -/
theorem measure_eq_tsum_cylW (ν : Measure (ℕ → α)) (n : ℕ) {X : Set (ℕ → α)}
    (hX : MeasurableSet X) : ν X = ∑' w : Fin n → α, ν (cylW w ∩ X) := by
  conv_lhs => rw [← Set.univ_inter X, ← iUnion_cylW n, Set.iUnion_inter]
  exact measure_iUnion (fun w w' hne => (pairwise_disjoint_cylW n hne).mono
      Set.inter_subset_left Set.inter_subset_left)
    (fun w => (measurableSet_cylW w).inter hX)

section Phat

variable {q : Measure α} {lstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- The level `x + L_n(ω)` as a natural number. -/
def level (lstep : α → ℤ) (x n : ℕ) (ω : ℕ → α) : ℕ := ((x : ℤ) + Lsum lstep n ω).toNat

theorem level_congr (x n : ℕ) {ω ω' : ℕ → α} (h : ∀ i < n, ω i = ω' i) :
    level lstep x n ω = level lstep x n ω' := by
  unfold level; rw [Lsum_congr le_rfl h]

theorem measurable_Lsum_restr (n : ℕ) :
    ∃ Φ : (Fin n → α) → ℤ, ∀ ω, Lsum lstep n ω = Φ (restr n ω) :=
  ⟨wordSum lstep n, fun ω => Lsum_eq_wordSum (lstep := lstep) le_rfl ω⟩

/-- `level` is a function of the first `n` coordinates. -/
theorem stronglyMeasurable_level_comp (x n : ℕ) (F : ℕ → ℝ) :
    StronglyMeasurable[(coordFiltration α) n] (fun ω => F (level lstep x n ω)) := by
  obtain ⟨Φ, hΦ⟩ := measurable_Lsum_restr (lstep := lstep) n
  have : (fun ω : ℕ → α => F (level lstep x n ω)) =
      fun ω => (fun w : Fin n → α => F (((x : ℤ) + Φ w).toNat)) (restr n ω) := by
    funext ω; simp only [level, hΦ]
  rw [this]
  exact stronglyMeasurable_restr_comp (α := α) n (fun w : Fin n → α => F (((x : ℤ) + Φ w).toNat))

theorem stronglyMeasurable_Lsum_coord (j n : ℕ) (hj : j ≤ n) :
    StronglyMeasurable[(coordFiltration α) n] (fun ω => (Lsum lstep j ω : ℝ)) := by
  have : (fun ω : ℕ → α => (Lsum lstep j ω : ℝ)) =
      fun ω => (fun w : Fin n → α => ((wordSum lstep j w : ℤ) : ℝ)) (restr n ω) := by
    funext ω; rw [Lsum_eq_wordSum (lstep := lstep) hj ω]; rfl
  rw [this]
  exact stronglyMeasurable_restr_comp (α := α) n (fun w : Fin n → α => ((wordSum lstep j w : ℤ) : ℝ))

/-- The set `{ω_n = s}` on a cylinder `cyl n u`: the Markov step. -/
theorem integral_cyl_step (x n : ℕ) (u : ℕ → α) {g : α → ℝ} (hg : Integrable g q) :
    ∫ ω in cyl n u, g (ω n) ∂(Phat q lstep x) =
      (Phat q lstep x (cyl n u)).toReal * ∫ s, g s ∂(qHat q lstep (level lstep x n u)) := by
  have hm : AEMeasurable (fun ω : ℕ → α => ω n) ((Phat q lstep x).restrict (cyl n u)) :=
    (measurable_pi_apply n).aemeasurable
  have e := integral_map (μ := (Phat q lstep x).restrict (cyl n u)) (φ := fun ω : ℕ → α => ω n)
    (f := g) hm (measurable_of_countable g).aestronglyMeasurable
  rw [map_restrict_cyl_eval, integral_smul_measure] at e
  rw [← e]; rfl

/-- The law of `ω n` under `P̂ₓ` is dominated by `3 q`. -/
theorem map_eval_le (x n : ℕ) :
    (Phat q lstep x).map (fun ω : ℕ → α => ω n) ≤ (3 : ℝ≥0∞) • q := by
  refine Measure.le_iff'.2 fun B => ?_
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hmeas : MeasurableSet ((fun ω : ℕ → α => ω n) ⁻¹' B) := (measurable_pi_apply n) hB
  rw [Measure.map_apply (measurable_pi_apply n) hB, measure_eq_tsum_cylW _ n hmeas,
    Measure.smul_apply, smul_eq_mul]
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  have key : ∀ w : Fin n → α, Phat q lstep x (cylW w ∩ (fun ω : ℕ → α => ω n) ⁻¹' B) ≤
      3 * q B * Phat q lstep x (cylW w) := by
    intro w
    set u := extWord w
    have e : cylW w = cyl n u := by
      rw [← cylW_eq_cyl (n := n)]; congr 1; funext i; exact (extWord_apply w i).symm
    rw [e]
    have h1 := congrArg (fun m => m B) (map_restrict_cyl_eval (q := q) (lstep := lstep) x n u)
    simp only [Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply (measurable_pi_apply n) hB,
      Measure.restrict_apply hmeas, Set.inter_comm] at h1
    rw [h1, mul_comm]
    refine mul_le_mul_left ?_ _
    have := qHat_le_three_smul (q := q) (lstep := lstep) (level lstep x n u) B
    simp only [Measure.smul_apply, smul_eq_mul] at this
    exact this
  calc ∑' w : Fin n → α, Phat q lstep x (cylW w ∩ (fun ω : ℕ → α => ω n) ⁻¹' B)
      ≤ ∑' w : Fin n → α, 3 * q B * Phat q lstep x (cylW w) := ENNReal.tsum_le_tsum key
    _ = 3 * q B * ∑' w : Fin n → α, Phat q lstep x (cylW w) := ENNReal.tsum_mul_left
    _ = 3 * q B := by
      have := measure_eq_tsum_cylW (Phat q lstep x) n MeasurableSet.univ
      simp only [Set.inter_univ, measure_univ] at this
      rw [← this, mul_one]
    _ = _ := rfl

/-- The one-step conditional mean `φ_g(l) = ∫ g d(q̂ l)`. -/
def stepMean (q : Measure α) (lstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (g : α → ℝ) (l : ℕ) : ℝ := ∫ s, g s ∂(qHat q lstep l)

theorem integrable_eval {g : α → ℝ} (hg : Integrable g q) (x n : ℕ) :
    Integrable (fun ω : ℕ → α => g (ω n)) (Phat q lstep x) := by
  refine (integrable_map_measure (g := g) (f := fun ω : ℕ → α => ω n)
    (measurable_of_countable g).aestronglyMeasurable (measurable_pi_apply n).aemeasurable).1 ?_
  exact (hg.smul_measure (by simp : (3 : ℝ≥0∞) ≠ ⊤)).mono_measure (map_eval_le x n)

theorem abs_stepMean_le {g : α → ℝ} (hg : Integrable g q) (l : ℕ) :
    |stepMean q lstep g l| ≤ 3 * ∫ s, |g s| ∂q := by
  unfold stepMean
  have h1 : |∫ s, g s ∂(qHat q lstep l)| ≤ ∫ s, |g s| ∂(qHat q lstep l) := by
    have := norm_integral_le_integral_norm (μ := qHat q lstep l) g
    simpa using this
  refine h1.trans ?_
  have h3 := integral_mono_measure (qHat_le_three_smul (q := q) (lstep := lstep) l)
    (Filter.Eventually.of_forall fun s => abs_nonneg (g s)) (hg.abs.smul_measure (by simp))
  rw [integral_smul_measure] at h3
  simpa using h3

theorem integrable_stepMean_level {g : α → ℝ} (hg : Integrable g q) (x n : ℕ) :
    Integrable (fun ω : ℕ → α => stepMean q lstep g (level lstep x n ω)) (Phat q lstep x) := by
  refine Integrable.of_bound (C := 3 * ∫ s, |g s| ∂q) ?_ ?_
  · have := stronglyMeasurable_level_comp (lstep := lstep) (α := α) x n (stepMean q lstep g)
    exact (this.mono ((coordFiltration α).le n)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by
      simpa using abs_stepMean_le (lstep := lstep) hg (level lstep x n ω)

/-- **Markov property, conditional-expectation form.** Under `P̂ₓ`, given `ℱ n`, the step `ω n`
has law `q̂ (x + L_n)`. -/
theorem condExp_step (x n : ℕ) {g : α → ℝ} (hg : Integrable g q) :
    (Phat q lstep x)[fun ω : ℕ → α => g (ω n) | (coordFiltration α) n] =ᵐ[Phat q lstep x]
      fun ω => stepMean q lstep g (level lstep x n ω) := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((coordFiltration α).le n)
    (integrable_eval hg x n) (fun S _ _ => (integrable_stepMean_level hg x n).integrableOn)
    (fun S hS _ => ?_)
    ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) x n
      (stepMean q lstep g)).aestronglyMeasurable)).symm
  obtain ⟨T, hT⟩ := coord_eq_iUnion_cylW hS
  have hm : ∀ w : T, MeasurableSet (cylW (w : Fin n → α)) := fun w => measurableSet_cylW _
  have hd := pairwise_disjoint_cylW_subtype T
  rw [hT, integral_iUnion hm hd (by rw [← hT]; exact (integrable_stepMean_level hg x n).integrableOn),
    integral_iUnion hm hd (by rw [← hT]; exact (integrable_eval hg x n).integrableOn)]
  refine tsum_congr fun w => ?_
  set u := extWord (w : Fin n → α)
  have e : cylW (w : Fin n → α) = cyl n u := by
    rw [← cylW_eq_cyl (n := n)]; congr 1; funext i; exact ((extWord_apply _ i).symm)
  rw [e, integral_cyl_step x n u hg]
  rw [setIntegral_congr_fun (measurableSet_cyl n u) (g := fun _ => stepMean q lstep g (level lstep x n u))]
  · rw [setIntegral_const]; simp [Measure.real, stepMean]
  · intro ω hω
    simp only [level_congr x n (fun i hi => hω i hi)]

/-- The level `x + L_n` is a measurable function of the sequence. -/
theorem measurable_level (x n : ℕ) : Measurable (level lstep x n : (ℕ → α) → ℕ) := by
  unfold level
  exact (measurable_of_countable (fun l : ℤ => (((x : ℤ) + l).toNat))).comp (measurable_Lsum lstep n)

/-- **Markov property, conditional-expectation form, level-dependent integrands.** For
`G l s` dominated by an integrable `B s`, the conditional expectation of `G (x + L_n) (ω n)` given
`ℱ n` is `∫ G (x + L_n) s d(q̂ (x + L_n))`. -/
theorem condExp_step_level (x n : ℕ) {G : ℕ → α → ℝ} {B : α → ℝ} (hB : Integrable B q)
    (hG : ∀ l s, |G l s| ≤ B s) :
    (Phat q lstep x)[fun ω : ℕ → α => G (level lstep x n ω) (ω n) | (coordFiltration α) n]
      =ᵐ[Phat q lstep x]
      fun ω => ∫ s, G (level lstep x n ω) s ∂(qHat q lstep (level lstep x n ω)) := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  have hGint : ∀ l, Integrable (G l) q := fun l =>
    hB.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by simpa using hG l s)
  have hbd : ∀ l, |∫ s, G l s ∂(qHat q lstep l)| ≤ 3 * ∫ s, B s ∂q := by
    intro l
    have h1 : |∫ s, G l s ∂(qHat q lstep l)| ≤ ∫ s, |G l s| ∂(qHat q lstep l) := by
      simpa using norm_integral_le_integral_norm (μ := qHat q lstep l) (G l)
    refine h1.trans ?_
    have hBabs : ∫ s, |G l s| ∂(qHat q lstep l) ≤ ∫ s, B s ∂(qHat q lstep l) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => abs_nonneg _)
        (integrable_qHat l hB) (Filter.Eventually.of_forall fun s => hG l s)
    refine hBabs.trans ?_
    have hB0 : 0 ≤ᵐ[q] B := Filter.Eventually.of_forall fun s => (abs_nonneg _).trans (hG (0 : ℕ) s)
    have h3 := integral_mono_measure (qHat_le_three_smul (q := q) (lstep := lstep) l) (Filter.Eventually.of_forall fun s => (abs_nonneg _).trans (hG (0 : ℕ) s))
      (hB.smul_measure (by simp))
    rw [integral_smul_measure] at h3
    simpa using h3
  have hmeasF : Measurable (fun ω : ℕ → α => G (level lstep x n ω) (ω n)) :=
    (measurable_of_countable (fun p : ℕ × α => G p.1 p.2)).comp
      ((measurable_level x n).prodMk (measurable_pi_apply n))
  have hf : Integrable (fun ω : ℕ → α => G (level lstep x n ω) (ω n)) (Phat q lstep x) :=
    (integrable_eval hB x n).mono' hmeasF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using hG _ _)
  have hgint : Integrable (fun ω : ℕ → α =>
      ∫ s, G (level lstep x n ω) s ∂(qHat q lstep (level lstep x n ω))) (Phat q lstep x) := by
    refine Integrable.of_bound (C := 3 * ∫ s, B s ∂q) ?_
      (Filter.Eventually.of_forall fun ω => by simpa using hbd (level lstep x n ω))
    exact ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) x n
      (fun l => ∫ s, G l s ∂(qHat q lstep l))).mono ((coordFiltration α).le n)).aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((coordFiltration α).le n) hf
    (fun S _ _ => hgint.integrableOn) (fun S hS _ => ?_)
    ((stronglyMeasurable_level_comp (lstep := lstep) (α := α) x n
      (fun l => ∫ s, G l s ∂(qHat q lstep l))).aestronglyMeasurable)).symm
  obtain ⟨T, hT⟩ := coord_eq_iUnion_cylW hS
  have hm : ∀ w : T, MeasurableSet (cylW (w : Fin n → α)) := fun w => measurableSet_cylW _
  have hd := pairwise_disjoint_cylW_subtype T
  rw [hT, integral_iUnion hm hd (by rw [← hT]; exact hgint.integrableOn),
    integral_iUnion hm hd (by rw [← hT]; exact hf.integrableOn)]
  refine tsum_congr fun w => ?_
  set u := extWord (w : Fin n → α)
  have e : cylW (w : Fin n → α) = cyl n u := by
    rw [← cylW_eq_cyl (n := n)]; congr 1; funext i; exact ((extWord_apply _ i).symm)
  rw [e]
  have h1 : ∫ ω in cyl n u, G (level lstep x n ω) (ω n) ∂(Phat q lstep x) =
      ∫ ω in cyl n u, G (level lstep x n u) (ω n) ∂(Phat q lstep x) :=
    setIntegral_congr_fun (measurableSet_cyl n u) fun ω hω => by
      simp only [level_congr x n (fun i hi => hω i hi)]
  rw [h1, integral_cyl_step x n u (hGint (level lstep x n u))]
  rw [setIntegral_congr_fun (measurableSet_cyl n u)
    (g := fun _ => ∫ s, G (level lstep x n u) s ∂(qHat q lstep (level lstep x n u)))]
  · rw [setIntegral_const]; simp [Measure.real]
  · intro ω hω
    simp only [level_congr x n (fun i hi => hω i hi)]

end Phat

end Filt2

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
