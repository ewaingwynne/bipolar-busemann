/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Markov

/-!
# K4: the conditional variance of the second coordinate is bounded below at large levels

For `RStepData q lstep rstep` and `rstep²` integrable, the variance
`xiVar l = ∫ (rstep s + D(l))² d(q̂ l)`, `D(l) = -∫ rstep d(q̂ l)`, satisfies
`xiVar l ≥ v₀ > 0` for all `l ≥ x₁` (`exists_xiVar_lower`).  The proof uses two atoms of `q`:
a point `s₁` with `lstep s₁ = 1` (so `rstep s₁ = -1`) and a point `s₂` with `lstep s₂ < 0`
(`exists_neg`, from the mean-zero condition), together with `|w_l(a) - 1| ≤ U(|a|)/U(l)` (K2) and
`U(l) ≥ (l+1)/μ` (F5(d)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ}

/-- A countable set of positive measure contains an atom of positive measure. -/
theorem exists_atom_pos [IsProbabilityMeasure q] {S : Set α} (h : 0 < q S) :
    ∃ s ∈ S, 0 < q {s} := by
  by_contra hcon
  push Not at hcon
  have : q S = 0 := by
    have hS : S = ⋃ s ∈ S, {s} := by ext; simp
    rw [hS]
    exact (measure_biUnion_null_iff (Set.to_countable S)).2 fun s hs =>
      nonpos_iff_eq_zero.1 (hcon s hs)
  exact absurd this h.ne'

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem exists_up : ∃ s, lstep s = 1 ∧ 0 < q {s} := by
  have h := SkipFreeStepLaw.pos_one (p := q.map lstep)
  rw [Measure.map_apply (measurable_lstep lstep) (measurableSet_singleton _)] at h
  obtain ⟨s, hs, hpos⟩ := exists_atom_pos h
  exact ⟨s, hs, hpos⟩

/-- Mean zero forces a support point with a strictly negative first increment. -/
theorem exists_neg : ∃ s, lstep s < 0 ∧ 0 < q {s} := by
  by_contra hcon
  push Not at hcon
  have hnn : ∀ᵐ s ∂q, 0 ≤ lstep s := by
    have : ∀ s, q {s} ≠ 0 → 0 ≤ lstep s := fun s hs => by
      by_contra h
      exact hs (nonpos_iff_eq_zero.1 (hcon s (not_le.1 h)))
    rw [ae_iff]
    have hS : {s | ¬ 0 ≤ lstep s} = ⋃ s ∈ {s | ¬ 0 ≤ lstep s}, {s} := by ext; simp
    rw [hS]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun s hs =>
      by_contra fun h => hs (this s h)
  have h0 : ∫ s, (lstep s : ℝ) ∂q = 0 := integral_lstep
  have hz : (fun s => (lstep s : ℝ)) =ᵐ[q] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (integrable_lstep (q := q) (lstep := lstep))).1 h0
    filter_upwards [hnn] with s hs
    simpa using (by exact_mod_cast hs : (0 : ℝ) ≤ lstep s)
  obtain ⟨s1, hs1, hpos⟩ := exists_up (q := q) (lstep := lstep)
  have : q {s1} = 0 := by
    have := ae_iff.1 hz
    refine measure_mono_null ?_ this
    intro s hs
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    simp [hs1]
  exact absurd this hpos.ne'

end

/-- Two-atom lower bound for the integral of a nonnegative function. -/
theorem integral_ge_two_atoms {μ : Measure α} {f : α → ℝ} (hf0 : ∀ s, 0 ≤ f s)
    (hfi : Integrable f μ) [IsFiniteMeasure μ] {s1 s2 : α} (h12 : s1 ≠ s2) :
    f s1 * μ.real {s1} + f s2 * μ.real {s2} ≤ ∫ s, f s ∂μ := by
  have hle : ∀ s, f s1 * ({s1} : Set α).indicator (fun _ => (1 : ℝ)) s +
      f s2 * ({s2} : Set α).indicator (fun _ => (1 : ℝ)) s ≤ f s := by
    intro s
    by_cases h1 : s = s1
    · subst h1; simp [h12]
    · by_cases h2 : s = s2
      · subst h2; simp [h1]
      · simp [h1, h2, hf0 s]
  have hi1 : Integrable (fun s => f s1 * ({s1} : Set α).indicator (fun _ => (1 : ℝ)) s) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).const_mul _
  have hi2 : Integrable (fun s => f s2 * ({s2} : Set α).indicator (fun _ => (1 : ℝ)) s) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).const_mul _
  have := integral_mono (hi1.add hi2) hfi hle
  rw [integral_add' hi1 hi2, integral_const_mul, integral_const_mul,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton s1),
    integral_indicator_const (1 : ℝ) (measurableSet_singleton s2)] at this
  simpa using this

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- `D(l) = -∫ rstep d(q̂ l)`. -/
def Dstep (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (l : ℕ) : ℝ := -∫ s, (rstep s : ℝ) ∂(qHat q lstep l)

/-- The conditional variance `∫ (rstep s + D(l))² d(q̂ l)` of the martingale increment. -/
def xiVar (q : Measure α) (lstep rstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (l : ℕ) : ℝ :=
  ∫ s, ((rstep s : ℝ) + Dstep q lstep rstep l) ^ 2 ∂(qHat q lstep l)

theorem xiVar_nonneg (l : ℕ) : 0 ≤ xiVar q lstep rstep l :=
  integral_nonneg fun s => sq_nonneg _

theorem qHat_real_singleton (l : ℕ) (s : α) :
    (qHat q lstep l).real {s} = hWeightR (q.map lstep) l (lstep s) * q.real {s} := by
  rw [Measure.real, qHat_apply_singleton, ENNReal.toReal_mul, hWeight,
    ENNReal.toReal_ofReal (hWeightR_nonneg _ _)]
  rfl

theorem integrable_sq_shift (hR : RStepData q lstep rstep)
    (hsq : Integrable (fun s => (rstep s : ℝ) ^ 2) q) (d : ℝ) :
    Integrable (fun s => ((rstep s : ℝ) + d) ^ 2) q := by
  have : (fun s => ((rstep s : ℝ) + d) ^ 2) =
      fun s => (rstep s : ℝ) ^ 2 + 2 * d * (rstep s : ℝ) + d ^ 2 := by funext s; ring
  rw [this]
  exact (hsq.add (hR.integrable_rstep.const_mul _)).add (integrable_const _)

/-- **K4.** There are `v₀ > 0` and `x₁` with `xiVar l ≥ v₀` for all `l ≥ x₁`. -/
theorem exists_xiVar_lower (hR : RStepData q lstep rstep)
    (hsq : Integrable (fun s => (rstep s : ℝ) ^ 2) q) :
    ∃ v0 : ℝ, 0 < v0 ∧ ∃ x1 : ℕ, ∀ l ≥ x1, v0 ≤ xiVar q lstep rstep l := by
  obtain ⟨s1, hs1, hp1⟩ := exists_up (q := q) (lstep := lstep)
  obtain ⟨s2, hs2, hp2⟩ := exists_neg (q := q) (lstep := lstep)
  have h12 : s1 ≠ s2 := fun h => by rw [h] at hs1; omega
  have hb1 : rstep s1 = -1 := (hR.eq_one_iff s1).1 hs1
  have hb2 : 0 ≤ rstep s2 := hR.nonneg s2 (by omega)
  set a1 : ℝ := q.real {s1} with ha1
  set a2 : ℝ := q.real {s2} with ha2
  have ha1p : 0 < a1 := ENNReal.toReal_pos hp1.ne' (measure_ne_top _ _)
  have ha2p : 0 < a2 := ENNReal.toReal_pos hp2.ne' (measure_ne_top _ _)
  set p := q.map lstep
  set μ0 : ℝ := stepVar p / (2 * upProb p) with hμ0
  have hμpos : 0 < μ0 := by
    have := SkipFreeStepLaw.stepVar_pos (p := p); have := SkipFreeStepLaw.upProb_pos (p := p)
    positivity
  set na := (lstep s2).natAbs
  refine ⟨min a1 (a2 / 2) / 2, by positivity, ⌈2 * μ0 * renewalU p na⌉₊, fun l hl => ?_⟩
  have hUl : 2 * renewalU p na ≤ renewalU p l := by
    have h1 : ((l : ℝ) + 1) / μ0 ≤ renewalU p l := add_one_div_mean_le_renewalU (p := p) l
    have h2 : 2 * μ0 * renewalU p na ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    rw [div_le_iff₀ hμpos] at h1
    have h3 : (2 * renewalU p na) * μ0 ≤ (l + 1 : ℝ) := by linarith
    have := one_le_renewalU (p := p) l
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hμpos]
  have hw2 : 1 / 2 ≤ hWeightR p l (lstep s2) := by
    have h1 := abs_hWeightR_sub_one_le p l (lstep s2)
    have hUl0 : 0 < renewalU p l := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
    have h2 : renewalU p na / renewalU p l ≤ 1 / 2 := by
      rw [div_le_iff₀ hUl0]; linarith
    have := (abs_le.1 (h1.trans h2)).1
    linarith
  have hw1 : 1 ≤ hWeightR p l (lstep s1) := by
    rw [hs1]; exact one_le_hWeightR_one l
  -- the integrand and the two-atom bound
  have hfi : Integrable (fun s => ((rstep s : ℝ) + Dstep q lstep rstep l) ^ 2) (qHat q lstep l) :=
    integrable_qHat l (integrable_sq_shift hR hsq _)
  have key := integral_ge_two_atoms (μ := qHat q lstep l)
    (f := fun s => ((rstep s : ℝ) + Dstep q lstep rstep l) ^ 2) (fun s => sq_nonneg _) hfi h12
  unfold xiVar
  refine le_trans ?_ key
  rw [qHat_real_singleton, qHat_real_singleton]
  set D := Dstep q lstep rstep l
  set m := min a1 (a2 / 2) with hm
  have hm1 : m ≤ a1 := min_le_left _ _
  have hm2 : m ≤ a2 / 2 := min_le_right _ _
  have hm0 : 0 ≤ m := le_min ha1p.le (by positivity)
  have hq1 : m ≤ hWeightR p l (lstep s1) * a1 := by nlinarith
  have hq2 : m ≤ hWeightR p l (lstep s2) * a2 := by nlinarith
  have hb2r : (0 : ℝ) ≤ rstep s2 := by exact_mod_cast hb2
  have hb1r : (rstep s1 : ℝ) = -1 := by exact_mod_cast hb1
  rw [hb1r]
  have hXY : 1 / 2 ≤ (-1 + D) ^ 2 + ((rstep s2 : ℝ) + D) ^ 2 := by
    nlinarith [sq_nonneg ((-1 + D) + ((rstep s2 : ℝ) + D)), hb2r]
  have e1 : m * (-1 + D) ^ 2 ≤ (-1 + D) ^ 2 * (hWeightR p l (lstep s1) * a1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq1 (sq_nonneg _)
  have e2 : m * ((rstep s2 : ℝ) + D) ^ 2 ≤
      ((rstep s2 : ℝ) + D) ^ 2 * (hWeightR p l (lstep s2) * a2) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
  have e3 : m * (1 / 2) ≤ m * ((-1 + D) ^ 2 + ((rstep s2 : ℝ) + D) ^ 2) :=
    mul_le_mul_of_nonneg_left hXY hm0
  linarith

end

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
