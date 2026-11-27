/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Hoeffding at fixed times and a union bound over all times

For a probability measure `κ` on `α` and a measurable `f : α → ℝ` with mean `m` and
`|f - m| ≤ b` almost everywhere, the partial sums `∑_{t<j} (f(ζ t) - m)` of an i.i.d. sequence
`ζ ~ κ^{⊗ℕ}` satisfy

* `hoeffding_upper`, `hoeffding_abs`: `P[ε ≤ ±∑_{t<j}(f(ζ t) - m)] ≤ exp(-ε²/(2 j b²))`;
* `infinitePi_exists_deviation_le`: a union bound over the times `1 ≤ j ≤ N`:
  `P[∃ j ∈ [1,N], ε ≤ |∑_{t<j}(f(ζ t) - m)|] ≤ 2 N exp(-ε²/(2 N b²))`.

No maximal inequality is used (Hoeffding at each fixed time, then a union bound).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Probability

variable {α : Type*} [MeasurableSpace α]

section Hoeffding

variable (κ : Measure α) [IsProbabilityMeasure κ] {f : α → ℝ} {m b : ℝ}

theorem integrable_of_ae_abs_sub_le (hf : Measurable f) (hb : ∀ᵐ a ∂κ, |f a - m| ≤ b) :
    Integrable f κ := by
  have h : Integrable (fun a => f a - m) κ :=
    Integrable.of_bound (hf.sub_const m).aestronglyMeasurable b
      (hb.mono fun a ha => by simpa [Real.norm_eq_abs] using ha)
  refine (h.add (integrable_const m)).congr ?_
  filter_upwards with a
  simp

theorem hoeffding_upper (hf : Measurable f) (hm : ∫ a, f a ∂κ = m)
    (hb : ∀ᵐ a ∂κ, |f a - m| ≤ b) (hbpos : 0 ≤ b) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ => κ).real
        {ζ | ε ≤ ∑ t ∈ Finset.range j, (f (ζ t) - m)} ≤
      Real.exp (-ε ^ 2 / (2 * j * b ^ 2)) := by
  set Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have hint := integrable_of_ae_abs_sub_le κ hf hb
  have hind : iIndepFun (fun (t : ℕ) (ζ : ℕ → α) => f (ζ t) - m) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => κ) (X := fun _ a => f a - m)
      (fun _ => hf.sub_const m)
  have hmap : ∀ t : ℕ, Q.map (fun ζ : ℕ → α => ζ t) = κ :=
    fun t => Measure.infinitePi_map_eval (fun _ : ℕ => κ) t
  let c : ℝ≥0 := (‖b - -b‖₊ / 2) ^ 2
  have hc : (c : ℝ) = b ^ 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
    rw [show b - -b = 2 * b by ring, abs_of_nonneg (by linarith)]
    push_cast; ring
  have hsub : ∀ t < j, HasSubgaussianMGF (fun ζ : ℕ → α => f (ζ t) - m) c Q := by
    intro t _
    have hmeas : Measurable (fun ζ : ℕ → α => ζ t) := measurable_pi_apply t
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -b) (b := b)
      ((hf.comp hmeas).sub_const m).aemeasurable ?_ ?_
    · have := ae_of_ae_map hmeas.aemeasurable (p := fun a => f a - m ∈ Set.Icc (-b) b)
        (by rw [hmap t]; exact hb.mono fun a ha => abs_le.1 ha)
      exact this
    · have h1 : ∫ ζ, (f (ζ t) - m) ∂Q = ∫ a, (f a - m) ∂(Q.map fun ζ : ℕ → α => ζ t) := by
        rw [integral_map hmeas.aemeasurable]
        exact (hf.sub_const m).aestronglyMeasurable
      rw [h1, hmap t, integral_sub hint (integrable_const m), hm]
      simp
  have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind hsub hε
  rw [hc] at this
  exact this

theorem hoeffding_abs (hf : Measurable f) (hm : ∫ a, f a ∂κ = m)
    (hb : ∀ᵐ a ∂κ, |f a - m| ≤ b) (hbpos : 0 ≤ b) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ => κ).real
        {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * j * b ^ 2)) := by
  set Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have h1 := hoeffding_upper κ hf hm hb hbpos j hε
  have h2 := hoeffding_upper κ (f := fun a => -f a) hf.neg (by rw [integral_neg, hm])
    (m := -m) (b := b) (hb.mono fun a ha => by
      rw [show -f a - -m = -(f a - m) by ring, abs_neg]; exact ha) hbpos j hε
  have hsub : {ζ : ℕ → α | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} ⊆
      {ζ | ε ≤ ∑ t ∈ Finset.range j, (f (ζ t) - m)} ∪
        {ζ | ε ≤ ∑ t ∈ Finset.range j, (-f (ζ t) - -m)} := by
    intro ζ hζ
    simp only [Set.mem_union] at hζ ⊢
    change ε ≤ _ at hζ
    change ε ≤ _ ∨ ε ≤ _
    have e : ∑ t ∈ Finset.range j, (-f (ζ t) - -m) = -∑ t ∈ Finset.range j, (f (ζ t) - m) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    rcases le_abs'.1 hζ with h | h
    · right; linarith
    · left; exact h
  calc Q.real {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|}
      ≤ Q.real ({ζ | ε ≤ ∑ t ∈ Finset.range j, (f (ζ t) - m)} ∪
        {ζ | ε ≤ ∑ t ∈ Finset.range j, (-f (ζ t) - -m)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Union bound over times** (Hoeffding at each fixed time, no maximal inequality). -/
theorem infinitePi_exists_deviation_le (hf : Measurable f) (hm : ∫ a, f a ∂κ = m)
    (hb : ∀ᵐ a ∂κ, |f a - m| ≤ b) (hbpos : 0 < b) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi fun _ : ℕ => κ)
        {ζ | ∃ j ∈ Finset.Icc 1 N, ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} ≤
      ENNReal.ofReal (2 * N * Real.exp (-ε ^ 2 / (2 * N * b ^ 2))) := by
  set Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have hset : {ζ : ℕ → α | ∃ j ∈ Finset.Icc 1 N, ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} =
      ⋃ j ∈ Finset.Icc 1 N, {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} := by
    ext ζ; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hj : ∀ j ∈ Finset.Icc 1 N, Q {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * N * b ^ 2))) := by
    intro j hjmem
    rw [Finset.mem_Icc] at hjmem
    have h1 := hoeffding_abs κ hf hm hb hbpos.le j hε.le
    rw [measureReal_def] at h1
    calc Q {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|}
        = ENNReal.ofReal (Q {ζ | ε ≤ |∑ t ∈ Finset.range j, (f (ζ t) - m)|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * j * b ^ 2))) := ENNReal.ofReal_le_ofReal h1
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have hjpos : (0 : ℝ) < j := by exact_mod_cast hjmem.1
        have hjN : (j : ℝ) ≤ N := by exact_mod_cast hjmem.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        gcongr
  calc _ ≤ ∑ j ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * N * b ^ 2))) :=
        Finset.sum_le_sum hj
    _ = ENNReal.ofReal (2 * N * Real.exp (-ε ^ 2 / (2 * N * b ^ 2))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end Hoeffding

end BipolarBusemann.Infrastructure.Probability

end
