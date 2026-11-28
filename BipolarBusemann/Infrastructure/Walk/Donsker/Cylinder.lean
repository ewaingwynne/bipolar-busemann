module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Finite-dimensional laws determine a law on `C(X, E)`

The Borel σ-algebra of `C(X, E)` (compact-open topology) is the cylinder σ-algebra
(`ContinuousMap.borel_eq_iSup_comap_eval`), hence two finite measures on `C(X, E)` whose images
under every finite restriction `f ↦ (f i)_{i ∈ s}` agree are equal.
-/

public section

open MeasureTheory MeasurableSpace Set
open scoped NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [SecondCountableTopology X]
  [SecondCountableTopology E] [LocallyCompactSpace X] [RegularSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- The restriction of a continuous map to a finite set of times. -/
@[expose] def finRestrict (s : Finset X) (f : C(X, E)) : ∀ _ : s, E := fun i ↦ f i

omit [SecondCountableTopology X] [SecondCountableTopology E] [LocallyCompactSpace X]
  [RegularSpace E] in
theorem measurable_finRestrict (s : Finset X) : Measurable (finRestrict (E := E) s) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : X)

/-- **Finite-dimensional distributions determine a finite measure on `C(X, E)`.** -/
theorem ext_of_finRestrict {μ ν : Measure C(X, E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfdd : ∀ s : Finset X, μ.map (finRestrict s) = ν.map (finRestrict s))
    (huniv : μ univ = ν univ) : μ = ν := by
  let c : C(X, E) → (X → E) := fun f ↦ f
  have hcyl : (borel C(X, E)) = MeasurableSpace.comap c (MeasurableSpace.pi) := by
    rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun x ↦ ?_
    rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := E)]
    rfl
  have hgen : (borel C(X, E)) = generateFrom {t | ∃ u ∈ measurableCylinders (fun _ : X ↦ E),
      c ⁻¹' u = t} := by
    rw [hcyl, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  refine ext_of_generate_finite _ hgen ((isPiSystem_measurableCylinders).comap c) ?_ huniv
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hu
  have h1 : c ⁻¹' cylinder s S = finRestrict s ⁻¹' S := rfl
  rw [h1]
  have := congrArg (fun m : Measure _ ↦ m S) (hfdd s)
  simpa [Measure.map_apply (measurable_finRestrict s) hS] using this

/-- The grid vector `(f (t (j + 1)))_{j < k}`. -/
@[expose] def gridVec (k : ℕ) (t : ℕ → ℝ≥0) (f : C(ℝ≥0, E)) : Fin k → E :=
  fun j ↦ f (t ((j : ℕ) + 1))

omit [SecondCountableTopology X] [SecondCountableTopology E] [LocallyCompactSpace X]
  [RegularSpace E] in
theorem measurable_gridVec_aux (k : ℕ) (t : ℕ → ℝ≥0) : Measurable (gridVec (E := E) k t) :=
  Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval (t ((j : ℕ) + 1))

/-- **Grid form of the uniqueness theorem.**  Two probability measures on `C(ℝ≥0, E)` whose
laws of `(f (t_1), …, f (t_k))` agree for every monotone grid `t` with `t 0 = 0` are equal. -/
theorem ext_of_gridVec
    {μ ν : Measure C(ℝ≥0, E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (t : ℕ → ℝ≥0), Monotone t → t 0 = 0 →
      μ.map (gridVec k t) = ν.map (gridVec k t)) : μ = ν := by
  refine ext_of_finRestrict (fun s ↦ ?_) (by simp)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · ext S hS
    rw [Measure.map_apply (measurable_finRestrict _) hS,
      Measure.map_apply (measurable_finRestrict _) hS]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have : S = univ := Subsingleton.eq_univ_of_nonempty hne
      simp [this]
  · have hk : 0 < s.card := Finset.card_pos.2 hs
    let o := s.orderIsoOfFin rfl
    let tt : ℕ → ℝ≥0 := fun i ↦
      if i = 0 then 0 else (o ⟨min (i - 1) (s.card - 1), by omega⟩ : ℝ≥0)
    have hmono : Monotone tt := by
      intro i i' hii'
      by_cases hi : i = 0
      · simp [tt, hi]
      · have hi' : i' ≠ 0 := by omega
        simp only [tt, hi, hi', ite_false]
        exact o.monotone (by simp only [Fin.mk_le_mk]; omega)
    have h0 : tt 0 = 0 := by simp [tt]
    have hgrid : ∀ j : Fin s.card, tt ((j : ℕ) + 1) = (o j : ℝ≥0) := by
      intro j
      simp only [tt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      congr 2
      ext
      simp only
      omega
    let Pre : (Fin s.card → E) → (∀ _ : s, E) := fun v i ↦ v (o.symm i)
    have hPre : Measurable Pre := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hfac : finRestrict (E := E) s = Pre ∘ gridVec s.card tt := by
      funext f i
      simp only [finRestrict, Function.comp, Pre, gridVec, hgrid, OrderIso.apply_symm_apply]
    rw [hfac, ← Measure.map_map hPre (measurable_gridVec_aux _ _),
      ← Measure.map_map hPre (measurable_gridVec_aux _ _), h s.card tt hmono h0]

end BipolarBusemann.Infrastructure.Walk.Donsker
