module

public import Mathlib

/-!
# C3b-factor: Lusin-Souslin measurable selection

`exists_measurable_selector_of_unique`: if `B ⊆ Ω × Y` is a Borel set whose section at every `ω` of a
Borel set `T` is a singleton (`Ω`, `Y` standard Borel), then there is a Borel `g : Ω → Y` with
`(ω, g ω) ∈ B` on `T`.  The proof: for Borel `U ⊆ Y` the set `T ∩ g⁻¹ U` is analytic (projection of a Borel
set) with analytic complement (the same for `Uᶜ` together with `Tᶜ`), hence Borel
(`AnalyticSet.measurableSet_of_compl`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open MeasureTheory Set

theorem exists_measurable_selector_of_unique {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (B : Set (Ω × Y)) (hB : MeasurableSet B)
    (T : Set Ω) (hT : MeasurableSet T) (hu : ∀ ω ∈ T, ∃! y, (ω, y) ∈ B) :
    ∃ g : Ω → Y, Measurable g ∧ ∀ ω ∈ T, (ω, g ω) ∈ B := by
  classical
  let _ := upgradeStandardBorel Ω
  obtain ⟨y0⟩ := ‹Nonempty Y›
  let g : Ω → Y := fun ω => if h : ω ∈ T then (hu ω h).choose else y0
  have hg : ∀ ω ∈ T, (ω, g ω) ∈ B := by
    intro ω hω
    simp only [g, hω, ↓reduceDIte]
    exact (hu ω hω).choose_spec.1
  have hgU : ∀ ω ∈ T, ∀ y, (ω, y) ∈ B → g ω = y := by
    intro ω hω y hy
    simp only [g, hω, ↓reduceDIte]
    exact (hu ω hω).choose_spec.2 y hy |>.symm ▸ rfl
  -- the analytic sets `A U = {ω ∈ T | ∃ y ∈ U, (ω, y) ∈ B}`
  let A : Set Y → Set Ω := fun U => Prod.fst '' (B ∩ (T ×ˢ U))
  have hA : ∀ U, MeasurableSet U → AnalyticSet (A U) := fun U hU =>
    (hB.inter (hT.prod hU)).analyticSet_image measurable_fst
  have hmem : ∀ U ω, ω ∈ A U ↔ ω ∈ T ∧ ∃ y ∈ U, (ω, y) ∈ B := by
    intro U ω
    constructor
    · rintro ⟨⟨ω', y⟩, ⟨hy, hω', hyU⟩, rfl⟩
      exact ⟨hω', y, hyU, hy⟩
    · rintro ⟨hω, y, hyU, hy⟩
      exact ⟨(ω, y), ⟨hy, hω, hyU⟩, rfl⟩
  have hcompl : ∀ U, (A U)ᶜ = Tᶜ ∪ A Uᶜ := by
    intro U
    ext ω
    simp only [mem_compl_iff, mem_union, hmem]
    constructor
    · intro h
      by_cases hω : ω ∈ T
      · right
        obtain ⟨y, hy⟩ := (hu ω hω).exists
        refine ⟨hω, y, ?_, hy⟩
        intro hyU
        exact h ⟨hω, y, hyU, hy⟩
      · left; exact hω
    · rintro (h | ⟨hω, y, hyU, hy⟩) ⟨hω', y', hyU', hy'⟩
      · exact h hω'
      · exact hyU ((hu ω hω).unique hy hy' ▸ hyU')
  refine ⟨g, ?_, hg⟩
  intro U hU
  have hAm : MeasurableSet (A U) :=
    (hA U hU).measurableSet_of_compl (by
      rw [hcompl, Set.union_eq_iUnion]
      exact AnalyticSet.iUnion (fun b => by cases b; exact hA Uᶜ hU.compl; exact hT.compl.analyticSet))
  have : g ⁻¹' U = A U ∪ (Tᶜ ∩ {_ω | y0 ∈ U}) := by
    ext ω
    simp only [mem_preimage, mem_union, hmem, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hω : ω ∈ T
    · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · intro h; exact ⟨g ω, h, hg ω hω⟩
      · rintro ⟨y, hyU, hy⟩; rw [hgU ω hω y hy]; exact hyU
    · simp only [g, hω, ↓reduceDIte, false_and, not_false_eq_true, true_and, false_or]
  rw [this]
  exact hAm.union (hT.compl.inter (MeasurableSet.const _))

end BipolarBusemann.Internal.Section4
