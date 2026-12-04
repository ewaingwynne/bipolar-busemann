module

public import Mathlib

/-!
# `lemma_4_12` (packet T6bF-pre), part 2: laws along a factor map

Generic transfer lemmas.  For `T : Ω → Ω'` a.e.-measurable for `P` and functions `f i : Ω' → β` a.e.-measurable
for `P.map T`:

* `iIndepFun_comp_iff`: `iIndepFun (f i ∘ T) P ↔ iIndepFun f (P.map T)`;
* `identDistrib_comp_iff`: `IdentDistrib (f ∘ T) (g ∘ T) P P ↔ IdentDistrib f g (P.map T) (P.map T)`;
* `ae_comp_iff_of_aemeasurable`: for an a.e.-measurable `f`, an a.s. property of `f ∘ T` is an a.s. property
  of `f` under `P.map T` (and conversely).

They avoid measurability of the sets involved: only null-measurability (through `Measure.map_apply₀`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann.Internal.Section4

variable {Ω Ω' β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β]

theorem iIndepFun_comp_iff {P : Measure Ω} {T : Ω → Ω'} (hT : AEMeasurable T P) {f : ι → Ω' → β}
    (hf : ∀ i, AEMeasurable (f i) (P.map T)) :
    iIndepFun (fun i => f i ∘ T) P ↔ iIndepFun f (P.map T) := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have key : ∀ (S : Finset ι) (sets : ι → Set β), (∀ i ∈ S, MeasurableSet (sets i)) →
      NullMeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) (P.map T) := fun S sets hs =>
    NullMeasurableSet.biInter S.countable_toSet fun i hi => (hf i).nullMeasurable (hs i hi)
  constructor
  · intro h S sets hs
    rw [Measure.map_apply₀ hT (key S sets hs)]
    have e1 : T ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ S, (f i ∘ T) ⁻¹' sets i := by
      simp only [Set.preimage_iInter₂]; rfl
    rw [e1, h S hs]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply₀ hT ((hf i).nullMeasurable (hs i hi))]
    rfl
  · intro h S sets hs
    have := h S hs
    rw [Measure.map_apply₀ hT (key S sets hs)] at this
    have e1 : T ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ S, (f i ∘ T) ⁻¹' sets i := by
      simp only [Set.preimage_iInter₂]; rfl
    rw [e1] at this
    rw [this]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply₀ hT ((hf i).nullMeasurable (hs i hi))]
    rfl

theorem identDistrib_comp_iff {P : Measure Ω} {T : Ω → Ω'} (hT : AEMeasurable T P) {f g : Ω' → β}
    (hf : AEMeasurable f (P.map T)) (hg : AEMeasurable g (P.map T)) :
    IdentDistrib (f ∘ T) (g ∘ T) P P ↔ IdentDistrib f g (P.map T) (P.map T) := by
  constructor
  · intro h
    refine ⟨hf, hg, ?_⟩
    have := h.map_eq
    rwa [← AEMeasurable.map_map_of_aemeasurable hf hT, ← AEMeasurable.map_map_of_aemeasurable hg hT] at this
  · intro h
    refine ⟨hf.comp_aemeasurable hT, hg.comp_aemeasurable hT, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hf hT, ← AEMeasurable.map_map_of_aemeasurable hg hT]
    exact h.map_eq

/-- An almost sure property of `f ∘ T` is an almost sure property of `f` for `P.map T`, for a.e.-measurable `f`
and a property of the values that need not be measurable. -/
theorem ae_comp_iff_of_aemeasurable {P : Measure Ω} {T : Ω → Ω'} (hT : AEMeasurable T P) {f : Ω' → β}
    (hf : AEMeasurable f (P.map T)) (A : Set β) (hA : MeasurableSet A) :
    (∀ᵐ ω ∂P, f (T ω) ∈ A) ↔ ∀ᵐ ω' ∂(P.map T), f ω' ∈ A := by
  rw [ae_iff, ae_iff]
  have hn : NullMeasurableSet (f ⁻¹' A) (P.map T) := hf.nullMeasurable hA
  have hn' : NullMeasurableSet {a | ¬ f a ∈ A} (P.map T) := hn.compl
  rw [Measure.map_apply₀ hT hn']
  rfl

theorem identDistrib_congr_ae {μ : Measure Ω} {ν : Measure Ω'} {f f' : Ω → β} {g g' : Ω' → β}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[ν] g') (h : IdentDistrib f g μ ν) : IdentDistrib f' g' μ ν :=
  ⟨h.aemeasurable_fst.congr hf, h.aemeasurable_snd.congr hg, by
    rw [← Measure.map_congr hf, ← Measure.map_congr hg]; exact h.map_eq⟩

end BipolarBusemann.Internal.Section4

end

end
