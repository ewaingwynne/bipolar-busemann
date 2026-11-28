module

public import BipolarBusemann.Infrastructure.Walk.Cond.TightMarkov

/-!
# The Markov property of `P̂ₓ` at a deterministic time, bounded real-valued joint form (packet IP5)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem measurable_comp_lev {x m : ℕ} (g : ℕ → (ℕ → α) → ℝ) (h1 : ∀ y : ℕ, Measurable (g y)) :
    Measurable fun ω : ℕ → α => g (lev lstep x m ω) ω := by
  have h2 : Measurable (fun p : (ℕ → α) × ℕ => g p.2 p.1) := measurable_from_prod_countable_left h1
  exact h2.comp (measurable_id.prodMk (measurable_lev (lstep := lstep) x m))

/-- The inner integral of a jointly measurable bounded function against `P̂_{lev ω}` is measurable. -/
theorem measurable_integral_Phat_lev (x m : ℕ) {Φ : (ℕ → α) → (ℕ → α) → ℝ}
    (hΦm : Measurable (Function.uncurry Φ)) :
    Measurable fun ω => ∫ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω)) :=
  measurable_comp_lev (lstep := lstep) (g := fun y ω => ∫ ξ, Φ ω ξ ∂(Phat q lstep y)) fun y =>
    (hΦm.stronglyMeasurable.integral_prod_right' (ν := Phat q lstep y)).measurable

/-- **Markov property of `P̂ₓ` at time `m`, joint form** (bounded real-valued). -/
theorem integral_Phat_shift_joint (x m : ℕ) {Φ : (ℕ → α) → (ℕ → α) → ℝ}
    (hΦm : Measurable (Function.uncurry Φ)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω ξ, |Φ ω ξ| ≤ C)
    (hdep : ∀ ω ω' : ℕ → α, (∀ i < m, ω i = ω' i) → ∀ ξ, Φ ω ξ = Φ ω' ξ) :
    ∫ ω, Φ ω (shiftN m ω) ∂(Phat q lstep x) =
      ∫ ω, (∫ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  set P := Phat q lstep x with hP
  have hψ0 : ∀ ω ξ, 0 ≤ Φ ω ξ + C := fun ω ξ => by
    have := neg_abs_le (Φ ω ξ); linarith [hC ω ξ]
  have hΦω : ∀ ω, Measurable (Φ ω) := fun ω => hΦm.comp measurable_prodMk_left
  have hψm : ∀ ω, Measurable fun ξ => ENNReal.ofReal (Φ ω ξ + C) := fun ω =>
    ENNReal.measurable_ofReal.comp ((hΦω ω).add_const C)
  have hdep' : ∀ ω ω' : ℕ → α, (∀ i < m, ω i = ω' i) → ∀ ξ,
      ENNReal.ofReal (Φ ω ξ + C) = ENNReal.ofReal (Φ ω' ξ + C) := fun ω ω' h ξ => by
    rw [hdep ω ω' h ξ]
  have hlin := lintegral_Phat_shift_joint (q := q) (lstep := lstep) x m
    (Φ := fun ω ξ => ENNReal.ofReal (Φ ω ξ + C)) hψm hdep'
  -- the shifted function
  have hsh : Measurable fun ω : ℕ → α => Φ ω (shiftN m ω) :=
    hΦm.comp (measurable_id.prodMk (measurable_shiftN m))
  have hshb : ∀ ω, |Φ ω (shiftN m ω)| ≤ C := fun ω => hC _ _
  have hint1 : Integrable (fun ω => Φ ω (shiftN m ω)) P :=
    Integrable.of_bound hsh.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hshb ω)
  -- the inner integral
  set g : (ℕ → α) → ℝ := fun ω => ∫ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω)) with hg
  have hgm : Measurable g := measurable_integral_Phat_lev x m hΦm
  have hgb : ∀ ω, |g ω| ≤ C := fun ω => by
    have := norm_integral_le_of_norm_le_const (μ := Phat q lstep (lev lstep x m ω))
      (f := fun ξ => Φ ω ξ) (C := C) (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs]; exact hC ω ξ)
    simpa using this
  have hint2 : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hgb ω)
  have hinner : ∀ ω, ∫⁻ ξ, ENNReal.ofReal (Φ ω ξ + C) ∂(Phat q lstep (lev lstep x m ω)) =
      ENNReal.ofReal (g ω + C) := fun ω => by
    have hi : Integrable (fun ξ => Φ ω ξ + C) (Phat q lstep (lev lstep x m ω)) :=
      (Integrable.of_bound (hΦω ω).aestronglyMeasurable C (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs]; exact hC ω ξ)).add (integrable_const C)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (hψ0 ω)),
      integral_add (Integrable.of_bound (hΦω ω).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hC ω ξ))
        (integrable_const C)]
    simp [hg]
  have hL : ∫⁻ ω, ENNReal.ofReal (Φ ω (shiftN m ω) + C) ∂P =
      ENNReal.ofReal (∫ ω, (Φ ω (shiftN m ω) + C) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hint1.add (integrable_const C))
      (Filter.Eventually.of_forall fun ω => hψ0 ω _)).symm
  have hR : ∫⁻ ω, ENNReal.ofReal (g ω + C) ∂P = ENNReal.ofReal (∫ ω, (g ω + C) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hint2.add (integrable_const C))
      (Filter.Eventually.of_forall fun ω => by
        show (0 : ℝ) ≤ g ω + C
        have := neg_abs_le (g ω); linarith [hgb ω])).symm
  simp_rw [hinner] at hlin
  rw [hL, hR] at hlin
  have hnn1 : 0 ≤ ∫ ω, (Φ ω (shiftN m ω) + C) ∂P :=
    integral_nonneg fun ω => hψ0 ω _
  have hnn2 : 0 ≤ ∫ ω, (g ω + C) ∂P :=
    integral_nonneg fun ω => by
      show (0 : ℝ) ≤ g ω + C
      have := neg_abs_le (g ω); linarith [hgb ω]
  have heq := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).1 hlin
  rw [integral_add hint1 (integrable_const C), integral_add hint2 (integrable_const C)] at heq
  linarith

end BipolarBusemann.Infrastructure.Walk.CondWalk
