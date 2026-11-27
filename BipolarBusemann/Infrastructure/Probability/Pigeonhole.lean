/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Chebyshev for i.i.d. sums and the pigeonhole on a lattice box

* `chebyshev_iid_sum`: for an i.i.d. sequence `ζ ~ κ^{⊗ℕ}` and `f ∈ L²(κ)` with mean `m` and
  variance `v`: `P[a ≤ |∑_{t<N} f(ζ t) - N m|] ≤ N v / a²`;
* `exists_box_finset`: the lattice points of `ℤ²` in a square of half-side `r` around a real point
  lie in a finset with at most `(2r+1)²` elements;
* `exists_point_mass_ge`: pigeonhole, a finite set of values carries a point with mass at least
  the total mass divided by the cardinality.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Probability

variable {α : Type*} [MeasurableSpace α]

theorem chebyshev_iid_sum (κ : Measure α) [IsProbabilityMeasure κ] {f : α → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 κ) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.infinitePi fun _ : ℕ => κ)
        {ζ | a ≤ |∑ t ∈ Finset.range N, f (ζ t) - N * ∫ x, f x ∂κ|} ≤
      ENNReal.ofReal (N * variance f κ / a ^ 2) := by
  set Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have hmp : ∀ t : ℕ, MeasurePreserving (fun ζ : ℕ → α => ζ t) Q κ :=
    fun t => measurePreserving_eval_infinitePi (fun _ : ℕ => κ) t
  have hmem : ∀ t : ℕ, MemLp (fun ζ : ℕ → α => f (ζ t)) 2 Q :=
    fun t => hf2.comp_measurePreserving (hmp t)
  have hind : iIndepFun (fun (t : ℕ) (ζ : ℕ → α) => f (ζ t)) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => κ) (X := fun _ a => f a) (fun _ => hf)
  have hXmem : MemLp (∑ t ∈ Finset.range N, fun ζ : ℕ → α => f (ζ t)) 2 Q :=
    memLp_finsetSum' _ (fun t _ => hmem t)
  have hvar : variance (∑ t ∈ Finset.range N, fun ζ : ℕ → α => f (ζ t)) Q =
      N * variance f κ := by
    rw [IndepFun.variance_sum (fun t _ => hmem t)
      (fun i _ j _ hij => hind.indepFun hij)]
    rw [Finset.sum_congr rfl (fun t _ => (hmp t).variance_fun_comp hf.aemeasurable)]
    simp
  have hint : ∀ t : ℕ, ∫ ζ, f (ζ t) ∂Q = ∫ x, f x ∂κ := fun t => by
    have h := integral_map (μ := Q) (φ := fun ζ : ℕ → α => ζ t) (hmp t).measurable.aemeasurable
      (f := f) (by rw [(hmp t).map_eq]; exact hf.aestronglyMeasurable)
    rw [(hmp t).map_eq] at h
    exact h.symm
  have hmean : Q[∑ t ∈ Finset.range N, fun ζ : ℕ → α => f (ζ t)] = N * ∫ x, f x ∂κ := by
    have : (∑ t ∈ Finset.range N, fun ζ : ℕ → α => f (ζ t)) =
        fun ζ => ∑ t ∈ Finset.range N, f (ζ t) := by
      ext ζ; simp [Finset.sum_apply]
    rw [this, integral_finsetSum _ (fun t _ => (hmem t).integrable one_le_two)]
    simp [hint]
  have h := meas_ge_le_variance_div_sq hXmem ha
  rw [hvar, hmean] at h
  refine le_trans (measure_mono fun ζ hζ => ?_) h
  simpa [Finset.sum_apply] using hζ

theorem card_Icc_ceil_floor_le (a r : ℝ) (hr : 0 ≤ r) :
    ((Finset.Icc ⌈a - r⌉ ⌊a + r⌋).card : ℝ) ≤ 2 * r + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (a + r)
  have h2 := Int.le_ceil (a - r)
  set z : ℤ := ⌊a + r⌋ + 1 - ⌈a - r⌉ with hz
  have hzR : (z : ℝ) ≤ 2 * r + 1 := by
    rw [hz]; push_cast; linarith
  by_cases h : 0 ≤ z
  · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [this]; exact hzR
  · have : z.toNat = 0 := Int.toNat_of_nonpos (not_le.1 h).le
    rw [this]; simp; positivity

/-- The lattice points of a square of half-side `r` around a real point lie in a finset with at
most `(2r+1)²` elements. -/
theorem exists_box_finset (a₁ a₂ r : ℝ) (hr : 0 ≤ r) :
    ∃ F : Finset (ℤ × ℤ), (∀ x : ℤ × ℤ,
        x ∈ F ↔ |(x.1 : ℝ) - a₁| ≤ r ∧ |(x.2 : ℝ) - a₂| ≤ r) ∧
      (F.card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  refine ⟨Finset.Icc ⌈a₁ - r⌉ ⌊a₁ + r⌋ ×ˢ Finset.Icc ⌈a₂ - r⌉ ⌊a₂ + r⌋, ?_, ?_⟩
  · intro x
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
      Int.ceil_le, Int.le_floor, abs_le, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [Finset.card_product, Nat.cast_mul, sq]
    exact mul_le_mul (card_Icc_ceil_floor_le a₁ r hr) (card_Icc_ceil_floor_le a₂ r hr)
      (Nat.cast_nonneg _) (by linarith)

/-- **Pigeonhole.** -/
theorem exists_point_mass_ge {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Ω → ℤ × ℤ)
    (F : Finset (ℤ × ℤ)) (hF : F.Nonempty) :
    ∃ x ∈ F, ρ (S ⁻¹' (F : Set (ℤ × ℤ))) ≤ F.card * ρ (S ⁻¹' {x}) := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image F (fun x => ρ (S ⁻¹' {x})) hF
  refine ⟨x, hx, ?_⟩
  calc ρ (S ⁻¹' (F : Set (ℤ × ℤ))) = ρ (⋃ y ∈ F, S ⁻¹' {y}) := by
        congr 1; ext ω; simp
    _ ≤ ∑ y ∈ F, ρ (S ⁻¹' {y}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ F, ρ (S ⁻¹' {x}) := Finset.sum_le_sum fun y hy => hmax y hy
    _ = F.card * ρ (S ⁻¹' {x}) := by simp

end BipolarBusemann.Infrastructure.Probability

end
