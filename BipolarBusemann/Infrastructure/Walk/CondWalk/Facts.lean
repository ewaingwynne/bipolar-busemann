/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Regeneration

/-!
# Facts K1, K2, K3 (signs), K5 about the `h`-transformed step law (HT2)

* `qHat_le_three_smul` (K1): `qHat x ≤ 3 • q` (with `3 : ℝ≥0∞`); pointwise on singletons `qHat_singleton_le`.
* `abs_hWeightR_sub_one_le` (K2): `|w_x(a) - 1| ≤ U(|a|)/U(x)` for every integer `a`.
* `mul_hWeightR_sub_one_nonneg` (K3, first coordinate): `a (w_x(a) - 1) ≥ 0` for `a ≤ 1`.
* `lintegral_Phat_zero_eq` (K5): `E⁰[f(L̂_j)] = E[f(L_j) U(L_j); T > j]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ}

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem ae_lstep_le_one : ∀ᵐ s ∂q, lstep s ≤ 1 :=
  ae_of_ae_map (measurable_lstep lstep).aemeasurable (SkipFreeStepLaw.ae_le_one (p := q.map lstep))

/-- **K1 (domination).** `qHat x ≤ 3 • q`. -/
theorem qHat_le_three_smul (x : ℕ) : qHat q lstep x ≤ (3 : ℝ≥0∞) • q := by
  refine Measure.le_iff'.2 fun A => ?_
  rw [qHat, withDensity_apply' _ A, Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ s in A, hWeight (q.map lstep) x (lstep s) ∂q ≤ ∫⁻ _ in A, 3 ∂q := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_lstep_le_one (q := q) (lstep := lstep))] with s hs
        exact (ENNReal.ofReal_le_ofReal (hWeightR_le_three x hs)).trans (by simp)
    _ = 3 * q A := setLIntegral_const A 3

/-- **K1** pointwise on singletons: `qHat x {s} ≤ 3 q{s}`. -/
theorem qHat_singleton_le (x : ℕ) (s : α) : qHat q lstep x {s} ≤ 3 * q {s} := by
  have := qHat_le_three_smul (q := q) (lstep := lstep) x {s}
  simpa using this

end

/-- **K2.** `|w_x(a) - 1| ≤ U(|a|)/U(x)` for every integer `a` (killed steps have `w = 0`). -/
theorem abs_hWeightR_sub_one_le (p : Measure ℤ) [SkipFreeStepLaw p] (x : ℕ) (a : ℤ) :
    |hWeightR p x a - 1| ≤ renewalU p a.natAbs / renewalU p x := by
  have hUx : 0 < renewalU p x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
  by_cases h : 0 ≤ (x : ℤ) + a
  · unfold hWeightR
    simp only [h, ↓reduceIte]
    have e : renewalU p ((x : ℤ) + a).toNat / renewalU p x - 1 =
        (renewalU p ((x : ℤ) + a).toNat - renewalU p x) / renewalU p x := by
      field_simp
    rw [e, abs_div, abs_of_pos hUx]
    exact div_le_div_of_nonneg_right (abs_renewalU_sub_le x a h) hUx.le
  · rw [hWeightR_eq_zero_of_neg (not_le.1 h)]
    simp only [zero_sub, abs_neg, abs_one]
    rw [le_div_iff₀ hUx, one_mul]
    exact renewalU_mono (by omega)

/-- **K3** (first coordinate, pointwise sign): `a (w_x(a) - 1) ≥ 0` for `a ≤ 1`. -/
theorem mul_hWeightR_sub_one_nonneg (p : Measure ℤ) [SkipFreeStepLaw p] (x : ℕ) {a : ℤ}
    (ha : a ≤ 1) : 0 ≤ (a : ℝ) * (hWeightR p x a - 1) := by
  rcases lt_or_ge a 1 with h | h
  · have := hWeightR_le_one_of_le_zero (p := p) x (by omega : a ≤ 0)
    have : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
    nlinarith
  · have : a = 1 := by omega
    subst this
    have := one_le_hWeightR_one (p := p) x
    simp only [Int.cast_one, one_mul]; linarith

/-- **K3** (second coordinate, pointwise sign): if `a = 1 ↔ b = -1` and `a ≤ 0 → b ≥ 0`, then
`b (1 - w_x(a)) ≥ 0`. -/
theorem mul_one_sub_hWeightR_nonneg (p : Measure ℤ) [SkipFreeStepLaw p] (x : ℕ) {a b : ℤ}
    (ha : a ≤ 1) (h1 : a = 1 ↔ b = -1) (h2 : a ≤ 0 → 0 ≤ b) :
    0 ≤ (b : ℝ) * (1 - hWeightR p x a) := by
  rcases lt_or_ge a 1 with h | h
  · have hw := hWeightR_le_one_of_le_zero (p := p) x (by omega : a ≤ 0)
    have : (0 : ℝ) ≤ b := by exact_mod_cast h2 (by omega)
    nlinarith
  · have ha1 : a = 1 := by omega
    have hb := h1.1 ha1
    subst ha1
    have := one_le_hWeightR_one (p := p) x
    rw [hb]; push_cast; nlinarith

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- **K5 (general start).** For `f : ℤ → ℝ≥0∞`,
`Eₓ^[f(L̂_j)] = E[f(x + L_j) U(x + L_j)/U(x); x + L_i ≥ 0, i ≤ j]`. -/
theorem lintegral_Phat_level (x j : ℕ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ ω, f ((x : ℤ) + Lsum lstep j ω) ∂(Phat q lstep x) =
      ∫⁻ ω in {ω | ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω},
        f ((x : ℤ) + Lsum lstep j ω) *
          ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep j ω).toNat /
            renewalU (q.map lstep) x) ∂(iidLaw q) := by
  have hH : DepFun j (fun ω : ℕ → α => f ((x : ℤ) + Lsum lstep j ω)) := fun ω ω' h => by
    simp only [Lsum_congr le_rfl h]
  rw [lintegral_Phat_eq x j hH]
  have hmeas : MeasurableSet {ω : ℕ → α | ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω} := by
    have : {ω : ℕ → α | ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω} =
        ⋂ i ∈ Finset.range (j + 1), {ω | 0 ≤ (x : ℤ) + Lsum lstep i ω} := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le measurable_const (measurable_const.add (measurable_Lsum lstep i))
  rw [← lintegral_indicator hmeas]
  refine lintegral_congr fun ω => ?_
  by_cases h : ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω : ℕ → α | ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω} from h)]
    unfold dens
    rw [if_pos h, mul_comm]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : ℕ → α | ∀ i ≤ j, 0 ≤ (x : ℤ) + Lsum lstep i ω} from h)]
    unfold dens
    rw [if_neg h, mul_zero]

/-- **K5.** `E⁰[f(L̂_j)] = E[f(L_j) U(L_j); T > j]` (`T` the first time the free walk is negative). -/
theorem lintegral_Phat_zero (j : ℕ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ ω, f (Lsum lstep j ω) ∂(Phat q lstep 0) =
      ∫⁻ ω in {ω | ∀ i ≤ j, 0 ≤ Lsum lstep i ω},
        f (Lsum lstep j ω) * ENNReal.ofReal (renewalU (q.map lstep) (Lsum lstep j ω).toNat)
        ∂(iidLaw q) := by
  have := lintegral_Phat_level (q := q) (lstep := lstep) 0 j f
  simp only [Nat.cast_zero, zero_add, renewalU_zero, div_one] at this
  exact this

/-- **K5** (`f = 1/U`): `E⁰[1/U(L̂_j)] = P[T > j]`. -/
theorem lintegral_Phat_zero_inv (j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (1 / renewalU (q.map lstep) (Lsum lstep j ω).toNat) ∂(Phat q lstep 0) =
      iidLaw q {ω | ∀ i ≤ j, 0 ≤ Lsum lstep i ω} := by
  have := lintegral_Phat_zero (q := q) (lstep := lstep) j
    (fun l => ENNReal.ofReal (1 / renewalU (q.map lstep) l.toNat))
  rw [this, ← setLIntegral_one (μ := iidLaw q) (s := {ω | ∀ i ≤ j, 0 ≤ Lsum lstep i ω})]
  refine setLIntegral_congr_fun ?_ fun ω hω => ?_
  · have : {ω : ℕ → α | ∀ i ≤ j, 0 ≤ Lsum lstep i ω} =
        ⋂ i ∈ Finset.range (j + 1), {ω | 0 ≤ Lsum lstep i ω} := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le measurable_const (measurable_Lsum lstep i)
  · have hU : 0 < renewalU (q.map lstep) (Lsum lstep j ω).toNat :=
      lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hU.ne']
    simp

/-- **K5.** `P̂₀[L̂_j < m] ≤ U(m) P[T > j]` (for `m : ℕ`). -/
theorem Phat_zero_level_lt_le (j m : ℕ) :
    Phat q lstep 0 {ω | Lsum lstep j ω < m} ≤
      ENNReal.ofReal (renewalU (q.map lstep) m) * iidLaw q {ω | ∀ i ≤ j, 0 ≤ Lsum lstep i ω} := by
  have hmeas : MeasurableSet {ω : ℕ → α | Lsum lstep j ω < m} :=
    measurableSet_lt (measurable_Lsum lstep j) measurable_const
  have h1 : Phat q lstep 0 {ω | Lsum lstep j ω < m} =
      ∫⁻ ω, ({l : ℤ | l < m}).indicator (fun _ => (1 : ℝ≥0∞)) (Lsum lstep j ω) ∂(Phat q lstep 0) := by
    rw [← lintegral_indicator_one hmeas]
    refine lintegral_congr fun ω => ?_
    by_cases h : Lsum lstep j ω < m <;> simp [h, Set.indicator]
  rw [h1, lintegral_Phat_zero, ← setLIntegral_const]
  refine lintegral_mono_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h : Lsum lstep j ω < m
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, one_mul]
    exact ENNReal.ofReal_le_ofReal (renewalU_mono (by omega))
  · simp [Set.indicator, h]

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
