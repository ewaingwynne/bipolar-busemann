/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Harmonic

/-!
# The `h`-transformed one-step kernel (HT1a, part 1)

Generic setting: a countable step type `α`, a probability measure `q` on `α` and a first-coordinate
increment `lstep : α → ℤ` such that the image law `p = q.map lstep` is a `SkipFreeStepLaw`.
With `U = renewalU p`, the weight `hWeight p x a = U(x + a) / U(x) · 1{x + a ≥ 0}` and
`qHat q lstep x = q.withDensity (s ↦ hWeight p x (lstep s))`.  Harmonicity of `U` says that
`qHat x` is a probability measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- The `h`-transform weight `U(x + a) / U(x) · 1{x + a ≥ 0}`, as a real number. -/
def hWeightR (p : Measure ℤ) (x : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ (x : ℤ) + a then renewalU p ((x : ℤ) + a).toNat / renewalU p x else 0

/-- The `h`-transform weight in `ℝ≥0∞`. -/
def hWeight (p : Measure ℤ) (x : ℕ) (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal (hWeightR p x a)

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- The `h`-transformed step law at level `x`:
`qHat x {s} = q{s} · U(x + lstep s) / U(x) · 1{x + lstep s ≥ 0}`. -/
def qHat (q : Measure α) (lstep : α → ℤ) (x : ℕ) : Measure α :=
  q.withDensity fun s => hWeight (q.map lstep) x (lstep s)

section
variable {p : Measure ℤ} [SkipFreeStepLaw p]

theorem hWeightR_nonneg (x : ℕ) (a : ℤ) : 0 ≤ hWeightR p x a := by
  unfold hWeightR
  split_ifs
  · have := one_le_renewalU (p := p) x
    have := one_le_renewalU (p := p) ((x : ℤ) + a).toNat
    positivity
  · exact le_rfl

omit [SkipFreeStepLaw p] in
theorem hWeightR_eq_zero_of_neg {x : ℕ} {a : ℤ} (h : (x : ℤ) + a < 0) :
    hWeightR p x a = 0 := by
  simp [hWeightR, not_le.2 h]

theorem hWeightR_le_one_of_le_zero (x : ℕ) {a : ℤ} (ha : a ≤ 0) : hWeightR p x a ≤ 1 := by
  unfold hWeightR
  split_ifs with h
  · have hU := one_le_renewalU (p := p) x
    rw [div_le_one (by linarith)]
    exact renewalU_mono (by omega)
  · exact zero_le_one

theorem one_le_hWeightR_one (x : ℕ) : 1 ≤ hWeightR p x 1 := by
  unfold hWeightR
  simp only [show (0 : ℤ) ≤ (x : ℤ) + 1 by omega, ↓reduceIte]
  have hU := one_le_renewalU (p := p) x
  rw [le_div_iff₀ (by linarith), one_mul]
  have : ((x : ℤ) + 1).toNat = x + 1 := by omega
  rw [this]
  exact renewalU_mono (by omega)

theorem hWeightR_one_le (x : ℕ) : hWeightR p x 1 ≤ 3 := by
  unfold hWeightR
  simp only [show (0 : ℤ) ≤ (x : ℤ) + 1 by omega, ↓reduceIte]
  have hU := one_le_renewalU (p := p) x
  have : ((x : ℤ) + 1).toNat = x + 1 := by omega
  rw [this, div_le_iff₀ (by linarith)]
  have h1 := renewalU_add_le (p := p) x 1
  have h2 := renewalU_le (p := p) 1
  norm_num at h2
  nlinarith

theorem hWeightR_le_three (x : ℕ) {a : ℤ} (ha : a ≤ 1) : hWeightR p x a ≤ 3 := by
  rcases lt_or_ge a 1 with h | h
  · exact (hWeightR_le_one_of_le_zero x (by omega)).trans (by norm_num)
  · have : a = 1 := by omega
    subst this; exact hWeightR_one_le x

/-- Harmonicity in weight form: `∑_{a ≤ 1} p{a} w_x(a) = 1`. -/
theorem sum_stepLaw_mul_hWeightR (x : ℕ) :
    ∑ a ∈ Finset.Icc (-(x : ℤ)) 1, p.real {a} * hWeightR p x a = 1 := by
  have hU := one_le_renewalU (p := p) x
  have h := sum_stepLaw_mul_renewalU (p := p) x
  have : ∑ a ∈ Finset.Icc (-(x : ℤ)) 1, p.real {a} * hWeightR p x a =
      (∑ a ∈ Finset.Icc (-(x : ℤ)) 1, p.real {a} * renewalU p (x + a).toNat) / renewalU p x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := (Finset.mem_Icc.1 ha).1
    simp only [hWeightR, show (0 : ℤ) ≤ (x : ℤ) + a by omega, ↓reduceIte]
    ring
  rw [this, h, div_self (by linarith)]

end

variable {q : Measure α} {lstep : α → ℤ}

theorem measurable_lstep (lstep : α → ℤ) : Measurable lstep := measurable_of_countable _

omit [Countable α] in
theorem qHat_apply_singleton (x : ℕ) (s : α) :
    qHat q lstep x {s} = hWeight (q.map lstep) x (lstep s) * q {s} := by
  rw [qHat, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- Total mass of `qHat x`: harmonicity of the renewal function. -/
theorem qHat_univ (x : ℕ) : qHat q lstep x Set.univ = 1 := by
  rw [qHat, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm := measurable_lstep lstep
  have : ∫⁻ s, hWeight (q.map lstep) x (lstep s) ∂q =
      ∫⁻ a, hWeight (q.map lstep) x a ∂(q.map lstep) := by
    rw [lintegral_map (measurable_of_countable _) hm]
  rw [this, lintegral_countable', tsum_eq_sum (s := Finset.Icc (-(x : ℤ)) 1)]
  · have h := sum_stepLaw_mul_hWeightR (p := q.map lstep) x
    have e : ∀ a ∈ Finset.Icc (-(x : ℤ)) 1,
        hWeight (q.map lstep) x a * (q.map lstep) {a} =
          ENNReal.ofReal ((q.map lstep).real {a} * hWeightR (q.map lstep) x a) := by
      intro a _
      rw [ENNReal.ofReal_mul measureReal_nonneg, hWeight, mul_comm]
      simp [Measure.real]
    rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg, h]
    · simp
    · intro a _; exact mul_nonneg measureReal_nonneg (hWeightR_nonneg x a)
  · intro a ha
    have h1 : 1 < a ∨ a < -(x : ℤ) := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at ha; omega
    rcases h1 with h1 | h1
    · have := stepLaw_real_eq_zero_of_one_lt (p := q.map lstep) h1
      have h0 : (q.map lstep) {a} = 0 := by
        simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using this
      simp [h0]
    · simp [hWeight, hWeightR_eq_zero_of_neg (by omega : (x : ℤ) + a < 0)]

instance isProbabilityMeasure_qHat (x : ℕ) : IsProbabilityMeasure (qHat q lstep x) :=
  ⟨qHat_univ x⟩

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
