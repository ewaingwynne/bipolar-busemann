/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Conditional expectation of a countable-valued variable given a fiberwise kernel (packet G5)

Kernel-free abstract lemma behind [BG25, Lemma 4.13/4.14] in the form used by `Prop37Cond`.
`X : Ω → β` (countable) and `Φ : Ω → Ψ` with a countable-valued function `ζΓ ∘ Φ`.  If
`μ(X = b, Φ ∈ H) = p b · μ(Φ ∈ H, ζΓ(Φ) = γ b)` for all measurable `H` and the weights `p` sum to
at most `1` on each fibre `γ = g`, then `E[1_{X ∈ S} | σ(Φ)] = Σ_{b ∈ S, γ b = ζΓ(Φ)} p b`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace BipolarBusemann.Internal.Quadrant

theorem lintegral_fiber_eq {Ω Ψ β Γ : Type*} [m0 : MeasurableSpace Ω] [MeasurableSpace Ψ]
    [Countable β] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {μ : Measure Ω} {Φ : Ω → Ψ} (hΦ : Measurable Φ) {X : Ω → β}
    (hX : ∀ b, MeasurableSet (X ⁻¹' {b}))
    {γ : β → Γ} {ζΓ : Ψ → Γ} (hζΓ : Measurable ζΓ)
    (p : β → ℝ≥0∞)
    (hA : ∀ b (H : Set Ψ), MeasurableSet H →
      μ (X ⁻¹' {b} ∩ Φ ⁻¹' H) = p b * μ (Φ ⁻¹' (H ∩ ζΓ ⁻¹' {γ b})))
    (S : Set β) {H : Set Ψ} (hH : MeasurableSet H) :
    ∫⁻ ζ in Φ ⁻¹' H, (∑' b : β, if γ b = ζΓ (Φ ζ) ∧ b ∈ S then p b else 0) ∂μ =
      μ (X ⁻¹' S ∩ Φ ⁻¹' H) := by
  have hmeasΘ : ∀ g : Γ, MeasurableSet (ζΓ ⁻¹' {g}) := fun g => hζΓ (measurableSet_singleton g)
  -- rewrite the integrand as a sum over `b` of indicators
  have e1 : ∀ ζ, (∑' b : β, if γ b = ζΓ (Φ ζ) ∧ b ∈ S then p b else 0) =
      ∑' b : β, (Φ ⁻¹' (ζΓ ⁻¹' {γ b})).indicator (fun _ => if b ∈ S then p b else 0) ζ := by
    intro ζ
    refine tsum_congr fun b => ?_
    by_cases h1 : γ b = ζΓ (Φ ζ) <;> by_cases h2 : b ∈ S <;>
      simp [Set.indicator, h1, h2, eq_comm]
  simp_rw [e1]
  rw [lintegral_tsum]
  · have e2 : ∀ b, ∫⁻ ζ in Φ ⁻¹' H, (Φ ⁻¹' (ζΓ ⁻¹' {γ b})).indicator
        (fun _ => if b ∈ S then p b else 0) ζ ∂μ =
        (if b ∈ S then p b else 0) * μ (Φ ⁻¹' (H ∩ ζΓ ⁻¹' {γ b})) := by
      intro b
      rw [lintegral_indicator (hΦ (hmeasΘ _)), setLIntegral_const, Measure.restrict_apply (hΦ (hmeasΘ _)),
        Set.preimage_inter, Set.inter_comm]
    simp_rw [e2]
    have e3 : ∀ b, (if b ∈ S then p b else 0) * μ (Φ ⁻¹' (H ∩ ζΓ ⁻¹' {γ b})) =
        μ ((X ⁻¹' {b}) ∩ Φ ⁻¹' H) * (if b ∈ S then 1 else 0) := by
      intro b
      rw [hA b H hH]; by_cases h : b ∈ S <;> simp [h]
    simp_rw [e3]
    have : X ⁻¹' S ∩ Φ ⁻¹' H = ⋃ b ∈ S, (X ⁻¹' {b} ∩ Φ ⁻¹' H) := by
      ext ζ; simp
    rw [this, measure_biUnion S.to_countable]
    · rw [tsum_subtype S (fun b => μ (X ⁻¹' {b} ∩ Φ ⁻¹' H))]
      refine tsum_congr fun b => ?_
      by_cases h : b ∈ S <;> simp [h, Set.indicator]
    · intro b _ b' _ hbb'
      refine Set.disjoint_left.2 fun ζ h1 h2 => hbb' ?_
      have := h1.1.symm.trans h2.1
      simpa using this
    · intro b _
      exact (hX b).inter (hΦ hH)
  · intro b
    exact Measurable.aemeasurable (measurable_const.indicator (hΦ (hmeasΘ _)))

theorem condExp_indicator_fiber {Ω Ψ β Γ : Type*} [m0 : MeasurableSpace Ω] [MeasurableSpace Ψ]
    [Countable β] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Ω → Ψ} (hΦ : Measurable Φ) {X : Ω → β}
    (hX : ∀ b, MeasurableSet (X ⁻¹' {b}))
    {γ : β → Γ} {ζΓ : Ψ → Γ} (hζΓ : Measurable ζΓ)
    (p : β → ℝ≥0∞)
    (hA : ∀ b (H : Set Ψ), MeasurableSet H →
      μ (X ⁻¹' {b} ∩ Φ ⁻¹' H) = p b * μ (Φ ⁻¹' (H ∩ ζΓ ⁻¹' {γ b})))
    (hp : ∀ g : Γ, (∑' b : β, if γ b = g then p b else 0) ≤ 1) (S : Set β) :
    μ[(X ⁻¹' S).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Φ inferInstance] =ᵐ[μ]
      fun ζ => (∑' b : β, if γ b = ζΓ (Φ ζ) ∧ b ∈ S then p b else 0).toReal := by
  set G : Ω → ℝ≥0∞ := fun ζ => ∑' b : β, if γ b = ζΓ (Φ ζ) ∧ b ∈ S then p b else 0 with hG
  have hGle : ∀ ζ, G ζ ≤ 1 := by
    intro ζ
    refine le_trans (tsum_le_tsum fun b => ?_) (hp (ζΓ (Φ ζ)))
    by_cases h1 : γ b = ζΓ (Φ ζ) <;> by_cases h2 : b ∈ S <;> simp [h1, h2]
  have hGfun : G = fun ζ => (fun g : Γ => ∑' b : β, if γ b = g ∧ b ∈ S then p b else 0)
      (ζΓ (Φ ζ)) := rfl
  have hFm : Measurable fun g : Γ => ∑' b : β, if γ b = g ∧ b ∈ S then p b else 0 :=
    measurable_of_countable _
  have hGm' : Measurable[MeasurableSpace.comap Φ inferInstance] G := by
    rw [hGfun]
    exact (hFm.comp hζΓ).comp (comap_measurable Φ)
  have hGm : Measurable G := hGm'.mono hΦ.comap_le le_rfl
  have hf_int : Integrable ((X ⁻¹' S).indicator (fun _ => (1 : ℝ))) μ := by
    have hS : MeasurableSet (X ⁻¹' S) := by
      have : X ⁻¹' S = ⋃ b ∈ S, X ⁻¹' {b} := by ext ζ; simp
      rw [this]; exact MeasurableSet.biUnion S.to_countable fun b _ => hX b
    exact (integrable_const (1 : ℝ)).indicator hS
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΦ.comap_le hf_int ?_ ?_ ?_).symm
  · intro s _ _
    refine Integrable.integrableOn ?_
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hGm.ennreal_toReal.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ζ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hGle ζ)
  · intro s hs _
    obtain ⟨H, hH, rfl⟩ := hs
    have hS : MeasurableSet (X ⁻¹' S) := by
      have : X ⁻¹' S = ⋃ b ∈ S, X ⁻¹' {b} := by ext ζ; simp
      rw [this]; exact MeasurableSet.biUnion S.to_countable fun b _ => hX b
    rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    rw [integral_toReal hGm.aemeasurable (Filter.Eventually.of_forall fun ζ =>
      lt_of_le_of_lt (hGle ζ) ENNReal.one_lt_top)]
    rw [lintegral_fiber_eq hΦ hX hζΓ p hA S hH, Set.inter_comm]
    rfl
  · exact (Measurable.ennreal_toReal hGm').aestronglyMeasurable

end BipolarBusemann.Internal.Quadrant

end
