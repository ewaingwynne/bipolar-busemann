module

public import Mathlib

/-!
# C3b-factor: the abstract measurable factorisation

`exists_measurable_factor_ae`: if `G` is rigid along `q` on a measurable set `T` (two points of `T`
with the same `q`-value have the same `G`-value), with `α` standard Borel and `β` countable, then
`G = Φ ∘ q` on `T` for a Borel map `Φ`.  The proof separates the countably many pairwise disjoint
analytic sets `q '' (T ∩ G⁻¹ {b})` by Borel sets (Lusin separation, `AnalyticSet.measurablySeparable`).

The measure hypotheses of the interface statement are not needed; `exists_measurable_factor` is the
measure-free form.  A `Nonempty β` hypothesis is added: without it the statement fails when `Ω`
is empty and `α` is not.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open MeasureTheory Set

/-- Measure-free abstract factorisation. -/
theorem exists_measurable_factor {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [Nonempty β] {q : Ω → α} {G : Ω → β}
    (hq : Measurable q) (hG : Measurable G) (T : Set Ω) (hT : MeasurableSet T)
    (hrig : ∀ ω ∈ T, ∀ ω' ∈ T, q ω = q ω' → G ω = G ω') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ ω ∈ T, G ω = Φ (q ω) := by
  classical
  let _ := upgradeStandardBorel α
  set A : β → Set α := fun b => q '' (T ∩ G ⁻¹' {b}) with hA
  have hAan : ∀ b, AnalyticSet (A b) := fun b =>
    (hT.inter (hG (measurableSet_singleton b))).analyticSet_image hq
  have hsep : ∀ b, ∃ C : Set α, A b ⊆ C ∧ Disjoint (⋃ b' : {b' // b' ≠ b}, A b'.1) C ∧
      MeasurableSet C := by
    intro b
    have han : AnalyticSet (⋃ b' : {b' // b' ≠ b}, A b'.1) :=
      AnalyticSet.iUnion (fun b' => hAan b'.1)
    refine (AnalyticSet.measurablySeparable (hAan b) han ?_)
    rw [Set.disjoint_left]
    rintro a ⟨ω, ⟨hωT, hωb⟩, rfl⟩ ha
    simp only [mem_iUnion] at ha
    obtain ⟨⟨b', hb'⟩, ω', ⟨hω'T, hω'b⟩, hω'q⟩ := ha
    have := hrig ω hωT ω' hω'T hω'q.symm
    simp only [mem_preimage, mem_singleton_iff] at hωb hω'b
    exact hb' (by rw [← hω'b, ← this, hωb])
  choose C hAC hdisj hCm using hsep
  obtain ⟨b0⟩ := ‹Nonempty β›
  let S : β → Set α := fun b => C b ∩ ⋂ b' ∈ {b' | b' ≠ b}, (C b')ᶜ
  have hSm : ∀ b, MeasurableSet (S b) := fun b =>
    (hCm b).inter (MeasurableSet.biInter (Set.to_countable _) (fun b' _ => (hCm b').compl))
  have hSdisj : ∀ b b', b ≠ b' → Disjoint (S b) (S b') := by
    intro b b' hbb'
    rw [Set.disjoint_left]
    rintro a ⟨_, ha2⟩ ⟨ha3, _⟩
    simp only [mem_iInter] at ha2
    exact ha2 b' (Ne.symm hbb') ha3
  let Φ : α → β := fun a => if h : ∃ b, a ∈ S b then h.choose else b0
  have hΦS : ∀ b a, a ∈ S b → Φ a = b := by
    intro b a ha
    have h : ∃ b, a ∈ S b := ⟨b, ha⟩
    simp only [Φ, h, ↓reduceDIte]
    by_contra hne
    exact Set.disjoint_left.1 (hSdisj _ _ hne) h.choose_spec ha
  refine ⟨Φ, ?_, ?_⟩
  · refine measurable_to_countable' (fun b => ?_)
    have : Φ ⁻¹' {b} = S b ∪ (if b = b0 then (⋃ b', S b')ᶜ else ∅) := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_union]
      constructor
      · intro h
        by_cases hex : ∃ b, a ∈ S b
        · left
          have : Φ a = hex.choose := by simp only [Φ, hex, ↓reduceDIte]
          rw [h] at this
          rw [this]; exact hex.choose_spec
        · right
          have : Φ a = b0 := by simp only [Φ, hex, ↓reduceDIte]
          have hb : b = b0 := by rw [← h, this]
          simp only [hb, ↓reduceIte]
          simpa using hex
      · rintro (h | h)
        · exact hΦS b a h
        · by_cases hb : b = b0
          · simp only [hb, ↓reduceIte] at h
            have hex : ¬ ∃ b, a ∈ S b := by simpa using h
            simp only [Φ, hex, ↓reduceDIte, hb]
          · simp only [hb, ↓reduceIte] at h; exact absurd h (Set.notMem_empty _)
    rw [this]
    refine (hSm b).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion hSm).compl
    · exact MeasurableSet.empty
  · intro ω hω
    have hmem : q ω ∈ S (G ω) := by
      refine ⟨hAC _ ⟨ω, ⟨hω, rfl⟩, rfl⟩, ?_⟩
      simp only [mem_iInter]
      intro b' hb' hmem'
      have : q ω ∈ ⋃ b'' : {b'' // b'' ≠ b'}, A b''.1 :=
        mem_iUnion.2 ⟨⟨G ω, fun h => hb' h.symm⟩, ⟨ω, ⟨hω, rfl⟩, rfl⟩⟩
      exact Set.disjoint_left.1 (hdisj b') this hmem'
    exact (hΦS _ _ hmem).symm

/-- The interface statement (§4 of `chain47-interface.md`), with the extra `[Nonempty β]`. -/
theorem exists_measurable_factor_ae {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [Nonempty β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : Ω → α} {G : Ω → β} (hq : Measurable q)
    (hG : Measurable G) (T : Set Ω) (hT : MeasurableSet T) (_hT0 : μ Tᶜ = 0)
    (hrig : ∀ ω ∈ T, ∀ ω' ∈ T, q ω = q ω' → G ω = G ω') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ ω ∈ T, G ω = Φ (q ω) :=
  exists_measurable_factor hq hG T hT hrig

end BipolarBusemann.Internal.Section4
