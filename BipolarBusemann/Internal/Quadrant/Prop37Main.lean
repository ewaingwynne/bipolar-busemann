/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37FinVec
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap

/-!
# Prop 3.7, assembly (packet G6; S37.8, conditional form)

* `indepFun_of_ae_preimage`: if every measurable event of `f` (of `g`) is a.e. equal to an event of `Y`
  (of `Y'`) and `Y ⟂ Y'`, then `f ⟂ g`.
* `prop_3_7_of_identification`: **conditional helper** (not the frozen statement).  The frozen
  conclusion of `prop_3_7` follows from the independence of the finite-side sequences
  (`indepFun_sideSeq`) once the two geometric facts of S37.8 are available:
  (a) almost surely both `qSideMap` are `some`, and
  (b) `σ(qSideMap side) ⊂ σ(M^{side}_s : s)` modulo null sets.
  Facts (a), (b) are hypotheses of this helper only; they are proved in `Prop37Lambda2.lean` (`ae_qSideMap_isSome`, `ae_hid`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem indepFun_of_ae_preimage {Ω β β' γ γ' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ] [MeasurableSpace γ']
    {f : Ω → β} {g : Ω → β'} {Y : Ω → γ} {Y' : Ω → γ'} (hY : IndepFun Y Y' μ)
    (hf : ∀ S : Set β, MeasurableSet S → ∃ T : Set γ, MeasurableSet T ∧ f ⁻¹' S =ᵐ[μ] Y ⁻¹' T)
    (hg : ∀ S : Set β', MeasurableSet S → ∃ T : Set γ', MeasurableSet T ∧ g ⁻¹' S =ᵐ[μ] Y' ⁻¹' T) :
    IndepFun f g μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hY ⊢
  intro S S' hS hS'
  obtain ⟨T, hT, hfT⟩ := hf S hS
  obtain ⟨T', hT', hgT'⟩ := hg S' hS'
  rw [measure_congr hfT, measure_congr hgT', measure_congr (hfT.inter hgT')]
  exact hY T T' hT hT'

/-- **Conditional helper for `prop_3_7`** (distinct name; the frozen statement is
`BipolarBusemann.prop_3_7`).  Given (a) almost-sure definedness and (b) the σ-algebra inclusion
`σ(qSideMap side) ⊂ σ(M^{side}_s : s)` mod null, the conclusion of `prop_3_7` follows from the
finite-side independence. -/
theorem prop_3_7_of_identification (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (xdp : XDPKind) (left : Bool)
    (hsome : ∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome)
    (hid : ∀ side : Bool, ∀ S : Set (Option LocalMap), MeasurableSet S →
      ∃ T : Set (ℕ → Option MapWM), MeasurableSet T ∧
        (fun ζ : ℕ → Step => qSideMap left xdp side ζ 0) ⁻¹' S =ᵐ[μ] sideSeq side left xdp ⁻¹' T) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0)
      (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ :=
  ⟨hsome, indepFun_of_ae_preimage (indepFun_sideSeq W hμ left xdp) (hid true) (hid false)⟩

end BipolarBusemann.Internal.Quadrant

end
