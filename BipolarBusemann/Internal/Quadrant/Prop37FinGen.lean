/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Tail
public import BipolarBusemann.Internal.Quadrant.Prop37Prod

/-!
# Prop 3.7, finite-`s` independence, step 1: the abstract argument (packet G6; S37.7)

`indep_of_determined`: if two measurable events `A`, `B` coincide, almost surely on `E_k(s)` and for
every `k ≥ 1`, with the events that the left (right) part of the past map lies in `SA` (`SB`), then
`μ(A ∩ B) = μ(A) μ(B)`.  This is the combination of `product_formula_of_determined` (with `C = univ`), the
reverse-martingale corollary `tendsto_integral_condExp_mul_condExp_mul_indicator`, tail triviality
(`tail_trivial`) and `μ(E_k(s)) → 1`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory Filter Topology

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

theorem integral_condExp_qFiltN_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (X : XDPKind) (k : ℕ) {f g : (ℕ → Step) → ℝ} {E : Set (ℕ → Step)} :
    ∫ ζ, μ[f | qFiltN μ X k] ζ * μ[g | qFiltN μ X k] ζ * E.indicator (fun _ => (1 : ℝ)) ζ ∂μ =
      ∫ ζ, μ[f | qFilt (hfun X) (k + 1)] ζ * μ[g | qFilt (hfun X) (k + 1)] ζ *
        E.indicator (fun _ => (1 : ℝ)) ζ ∂μ := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  refine integral_congr_ae ?_
  filter_upwards [condExp_qFiltN μ X k f, condExp_qFiltN μ X k g] with ζ h1 h2
  rw [h1, h2]

/-- **Finite-`s` independence from determinacy.** -/
theorem indep_of_determined (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (left : Bool) (X : XDPKind) (s : ℕ) (SA SB : Set (Option MAll)) {A B : Set (ℕ → Step)}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : ∀ k, 1 ≤ k → ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ A ↔ qPast ζ k ∈ SL left X SA))
    (hB : ∀ k, 1 ≤ k → ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ B ↔ qPast ζ k ∈ SR left X SB)) :
    μ (A ∩ B) = μ A * μ B := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hRM := BipolarBusemann.Infrastructure.ReverseMart.tendsto_integral_condExp_mul_condExp_mul_indicator
    (m0 := (inferInstance : MeasurableSpace (ℕ → Step))) (P := μ) (F := qFiltN μ X)
    (qFiltN_le μ X) (qFiltN_antitone W hμ X) (fun E hE => tail_trivial W hμ X hE)
    (f := A.indicator fun _ => (1 : ℝ)) (g := B.indicator fun _ => (1 : ℝ)) (C := 1)
    ((measurable_const.indicator hAm).aestronglyMeasurable)
    ((measurable_const.indicator hBm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ A <;> simp [Set.indicator, h])
    (Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ B <;> simp [Set.indicator, h])
    (E := fun k => Ek s (k + 1)) (fun k => measurableSet_Ek s (k + 1))
    ((tendsto_measure_Ek W hμ s).comp (tendsto_add_atTop_nat 1))
  -- the finite-`k` identity
  have hfin : ∀ k, ∫ ζ, μ[A.indicator (fun _ => (1 : ℝ)) | qFiltN μ X k] ζ *
        μ[B.indicator (fun _ => (1 : ℝ)) | qFiltN μ X k] ζ *
        (Ek s (k + 1)).indicator (fun _ => (1 : ℝ)) ζ ∂μ = μ.real (A ∩ B ∩ Ek s (k + 1)) := by
    intro k
    rw [integral_condExp_qFiltN_eq W hμ X k]
    have := product_formula_of_determined W hμ (k := k + 1) (by omega) left X SA SB s hAm hBm
      (hA (k + 1) (by omega)) (hB (k + 1) (by omega))
      (C := Set.univ) (@MeasurableSet.univ _ (qFilt (hfun X) (k + 1)))
    simp only [Set.inter_univ, Measure.restrict_univ] at this
    exact this.symm
  simp_rw [hfin] at hRM
  -- `μ.real (A ∩ B ∩ E_k) → μ.real (A ∩ B)`
  have hAB : Tendsto (fun k => μ.real (A ∩ B ∩ Ek s (k + 1))) atTop (𝓝 (μ.real (A ∩ B))) := by
    have h1 : Tendsto (fun k => μ (Ek s (k + 1))) atTop (𝓝 1) :=
      (tendsto_measure_Ek W hμ s).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => μ.real (Ek s (k + 1))ᶜ) atTop (𝓝 0) := by
      have h1' : Tendsto (fun k => μ.real (Ek s (k + 1))) atTop (𝓝 1) := by
        simpa [Measure.real, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1'
      simp only [sub_self] at this
      refine this.congr fun k => ?_
      rw [probReal_compl_eq_one_sub (measurableSet_Ek s (k + 1))]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k => μ.real (A ∩ B) - μ.real (Ek s (k + 1))ᶜ)
      (h := fun _ => μ.real (A ∩ B)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := μ.real (A ∩ B))).sub h2
    · exact Filter.Eventually.of_forall fun k => by
        have : μ.real (A ∩ B) ≤ μ.real (A ∩ B ∩ Ek s (k + 1)) + μ.real (Ek s (k + 1))ᶜ := by
          calc μ.real (A ∩ B) ≤ μ.real ((A ∩ B ∩ Ek s (k + 1)) ∪ (Ek s (k + 1))ᶜ) :=
                measureReal_mono (fun x hx => by
                  by_cases h : x ∈ Ek s (k + 1)
                  · exact Or.inl ⟨hx, h⟩
                  · exact Or.inr h)
            _ ≤ _ := measureReal_union_le _ _
        linarith
    · exact Filter.Eventually.of_forall fun k => measureReal_mono Set.inter_subset_left
  have hlim := tendsto_nhds_unique hAB hRM
  rw [integral_indicator_const (1 : ℝ) hAm, integral_indicator_const (1 : ℝ) hBm] at hlim
  simp only [smul_eq_mul, mul_one] at hlim
  have : μ.real (A ∩ B) = μ.real A * μ.real B := hlim
  simp only [Measure.real] at this
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ B)), this, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top μ A), ENNReal.ofReal_toReal (measure_ne_top μ B)]

end BipolarBusemann.Internal.Quadrant

end
