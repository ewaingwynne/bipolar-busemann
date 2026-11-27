/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.IIDShift

/-!
# Truncation of a law and the change of measure for i.i.d. products

For a probability measure `ν` on `α` and a measurable `B` with `ν B ≠ 0`, the truncated law is
`ν_B = ProbabilityTheory.cond ν B = (ν B)⁻¹ • ν.restrict B`.

* `pi_restrict_box`: `(ν^{⊗ι}).restrict (B^ι) = (ν B)^{|ι|} • (ν_B)^{⊗ι}` on a finite product;
* `infinitePi_cond_le`: for a measurable event `E` depending on the first `N` coordinates,
  `(ν B)^N · (ν_B)^{⊗ℕ}(E) ≤ ν^{⊗ℕ}(E)`;
* `integral_cond_eq`: `∫ f d ν_B = (ν B)⁻¹ ∫_B f dν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open BipolarBusemann.Infrastructure.Walk
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Probability

variable {α : Type*} [MeasurableSpace α]

/-- The restriction of a finite product measure to the box `B^ι` is `(ν B)^{|ι|}` times the product
of the truncated laws. -/
theorem pi_restrict_box {ι : Type*} [Fintype ι] (ν : Measure α) [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) (hpos : ν B ≠ 0) :
    (Measure.pi fun _ : ι => ν).restrict (Set.univ.pi fun _ => B) =
      (ν B) ^ Fintype.card ι • Measure.pi fun _ : ι => ν[|B] := by
  have hne : ν B ≠ ⊤ := measure_ne_top ν B
  have : IsProbabilityMeasure ν[|B] := cond_isProbabilityMeasure hpos
  have h : (Measure.pi fun _ : ι => ν[|B]) =
      ((ν B)⁻¹) ^ Fintype.card ι •
        (Measure.pi fun _ : ι => ν).restrict (Set.univ.pi fun _ => B) := by
    refine Measure.pi_eq fun s hs => ?_
    have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.smul_apply, Measure.restrict_apply hbox, ← Set.pi_inter_distrib, Measure.pi_pi]
    simp only [cond_apply hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by rw [Set.inter_comm]
  rw [h, smul_smul, ← mul_pow, ENNReal.mul_inv_cancel hpos hne]
  simp

/-- The change of measure: events depending on the first `N` coordinates. -/
theorem infinitePi_cond_le (ν : Measure α) [IsProbabilityMeasure ν] {B : Set α}
    (hB : MeasurableSet B) (hpos : ν B ≠ 0) (N : ℕ) {E : Set (ℕ → α)} (hE : MeasurableSet E)
    (hd : DepsBelow N E) (a : α) :
    (ν B) ^ N * (Measure.infinitePi fun _ : ℕ => ν[|B]) E ≤
      (Measure.infinitePi fun _ : ℕ => ν) E := by
  have : IsProbabilityMeasure ν[|B] := cond_isProbabilityMeasure hpos
  set I : Finset ℕ := Finset.range N with hI
  let ext : (I → α) → (ℕ → α) := fun f t => if h : t ∈ I then f ⟨t, h⟩ else a
  have hext : Measurable ext := by
    refine Measurable.of_eval fun t => ?_
    by_cases h : t ∈ I
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  set E' : Set (I → α) := ext ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := hext hE
  have hEeq : E = I.restrict ⁻¹' E' := by
    ext ω
    simp only [hE', Set.mem_preimage]
    refine hd _ _ fun i hi => ?_
    simp [ext, hI, Finset.mem_range, hi, Finset.restrict]
  have key : ∀ κ : Measure α, IsProbabilityMeasure κ →
      (Measure.infinitePi fun _ : ℕ => κ) E = (Measure.pi fun _ : I => κ) E' := by
    intro κ hκ
    rw [hEeq, ← Measure.map_apply (Finset.measurable_restrict I) hE'm,
      Measure.infinitePi_map_restrict]
  rw [key ν inferInstance, key ν[|B] inferInstance]
  have h := pi_restrict_box (ι := I) ν hB hpos
  have hc : Fintype.card I = N := by simp [hI]
  rw [hc] at h
  calc (ν B) ^ N * (Measure.pi fun _ : I => ν[|B]) E'
      = ((ν B) ^ N • (Measure.pi fun _ : I => ν[|B])) E' := by simp
    _ = ((Measure.pi fun _ : I => ν).restrict (Set.univ.pi fun _ => B)) E' := by rw [h]
    _ ≤ _ := Measure.restrict_le_self E'

/-- `∫ f d ν_B = (ν B)⁻¹ ∫_B f dν`. -/
theorem integral_cond_eq (ν : Measure α) [IsProbabilityMeasure ν] (B : Set α) (f : α → ℝ) :
    ∫ x, f x ∂ν[|B] = ((ν B).toReal)⁻¹ * ∫ x in B, f x ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

end BipolarBusemann.Infrastructure.Probability

end
