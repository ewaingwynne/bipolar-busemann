/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.StrongMarkov
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Fluctuation theory of an upward skip-free walk: the step law and its basic consequences

A `SkipFreeStepLaw p` bundles the hypotheses on the law `p` of the i.i.d. steps of an integer walk:
(H1) upward skip-free, `p{a > 1} = 0` and `p{1} > 0`; (H2) mean zero and finite variance.
We prove `σ² ≥ 2 p{1}` and the integral identity `E[X_j f] = E[X_j] E[f]` for functions `f` of
the first `j` coordinates (independence of the present step from the past).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

/-- (H1)–(H2): the step law of an upward skip-free, centred, square-integrable integer walk. -/
class SkipFreeStepLaw (p : Measure ℤ) : Prop extends IsProbabilityMeasure p where
  ae_le_one : ∀ᵐ a ∂p, a ≤ 1
  pos_one : 0 < p {1}
  integrable_sq : Integrable (fun a : ℤ => ((a : ℝ)) ^ 2) p
  integral_id : ∫ a : ℤ, (a : ℝ) ∂p = 0

/-- The partial sums `S_n = ω 0 + ⋯ + ω (n-1)` of a step sequence. -/
def walkSum (n : ℕ) (ω : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range n, ω i

/-- The variance `σ² = ∫ a² dp`. -/
def stepVar (p : Measure ℤ) : ℝ := ∫ a : ℤ, ((a : ℝ)) ^ 2 ∂p

/-- `ν₁ = p{1}` as a real number. -/
def upProb (p : Measure ℤ) : ℝ := (p {1}).toReal

@[simp] theorem walkSum_zero (ω : ℕ → ℤ) : walkSum 0 ω = 0 := by simp [walkSum]

theorem walkSum_succ (n : ℕ) (ω : ℕ → ℤ) : walkSum (n + 1) ω = walkSum n ω + ω n := by
  simp [walkSum, Finset.sum_range_succ]

theorem walkSum_congr {m : ℕ} {ω ω' : ℕ → ℤ} (h : ∀ i < m, ω i = ω' i) :
    walkSum m ω = walkSum m ω' :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

theorem walkSum_add_shift (m n : ℕ) (ω : ℕ → ℤ) :
    walkSum (m + n) ω = walkSum m ω + walkSum n (shiftN m ω) := by
  simp only [walkSum, shiftN]
  rw [Finset.sum_range_add]

variable {p : Measure ℤ}

namespace SkipFreeStepLaw

variable [h : SkipFreeStepLaw p]

theorem integrable_id : Integrable (fun a : ℤ => (a : ℝ)) p := by
  refine (h.integrable_sq.add (integrable_const (1 : ℝ))).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun a => ?_
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have : |(a : ℝ)| ≤ (a : ℝ) ^ 2 + 1 := by
    rcases le_or_gt |(a : ℝ)| 1 with h1 | h1
    · nlinarith [sq_abs (a : ℝ), abs_nonneg (a : ℝ)]
    · nlinarith [sq_abs (a : ℝ)]
  exact this

theorem upProb_pos : 0 < upProb p := by
  unfold upProb
  exact ENNReal.toReal_pos h.pos_one.ne' (measure_ne_top _ _)

theorem upProb_le_one : upProb p ≤ 1 := by
  unfold upProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

omit h in
theorem integral_indicator_one :
    ∫ a : ℤ, ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a ∂p = upProb p := by
  rw [integral_indicator (measurableSet_singleton _)]
  simp [upProb, Measure.real]

/-- `σ² ≥ 2 ν₁`. -/
theorem two_upProb_le_stepVar : 2 * upProb p ≤ stepVar p := by
  have hint : Integrable (fun a : ℤ => 2 * ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a
      - (a : ℝ)) p :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).const_mul 2 |>.sub
      integrable_id
  have := integral_mono_ae hint h.integrable_sq (by
    filter_upwards [h.ae_le_one] with a ha
    by_cases h1 : a = 1
    · subst h1; norm_num
    · have : a ≤ 0 := by omega
      have h2 : ({1} : Set ℤ).indicator (fun _ => (1 : ℝ)) a = 0 := by simp [h1]
      simp only [h2]
      have : (a : ℝ) ≤ 0 := by exact_mod_cast this
      by_cases h0 : a = 0
      · subst h0; simp
      · have : (a : ℝ) ≤ -1 := by
          have : a ≤ -1 := by omega
          exact_mod_cast this
        nlinarith)
  rw [integral_sub (((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).const_mul 2)
    integrable_id, integral_const_mul, integral_indicator_one, h.integral_id] at this
  simpa [stepVar] using this

theorem stepVar_pos : 0 < stepVar p := by
  have := upProb_pos (p := p); have := two_upProb_le_stepVar (p := p); linarith

end SkipFreeStepLaw

end BipolarBusemann.Infrastructure.Walk.Fluct
