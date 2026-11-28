/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37DictPin
public import BipolarBusemann.Internal.Quadrant.Prop37Main

/-!
# Prop 3.7, identification of the infinite sides (packet G6b; G5) and the main assembly

* `qSideMap_eq_lamLim`: for a good sample path, `qSideMap` is the limit `lamLim (gRead side)` of the ball
  readings of the finite sides `(M^side_s)_s`;
* `ae_hid`: the hypothesis `hid` of `prop_3_7_of_identification`;
* `prop_3_7_main`: the statement of the anchor `prop_3_7`.
-/

@[expose] public section

noncomputable section

open scoped Classical
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

theorem qSideMap_eq_lamLim (hg : BeadGood ζ) (X : XDPKind) (q side : Bool) {p : ℕ → ℕ}
    (hqg : qGeod q X ζ 0 = some p) {x : LocalMap}
    (hx : ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0) = some x) :
    qSideMap q X side ζ 0 = lamLim (gRead side) (sideSeq side q X ζ) := by
  have hq : qSideMap q X side ζ 0 = some x := by
    unfold qSideMap; rw [hqg]; exact hx
  rw [hq]
  symm
  refine lamLim_eq_some (fun r => ⟨?_, ?_⟩)
  · obtain ⟨s0, hs0⟩ := read_correct_eventually hg X q side hqg hx r
    exact Filter.eventually_atTop.2 ⟨s0, fun s hs c hc => hs0 s hs c hc⟩
  · exact Filter.frequently_atTop.2 fun s0 => read_frequently hg X q side hqg hx r s0

theorem ae_hid (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind)
    (left : Bool) (side : Bool) (S : Set (Option LocalMap)) (hS : MeasurableSet S) :
    ∃ T : Set (ℕ → Option MapWM), MeasurableSet T ∧
      (fun ζ : ℕ → Step => qSideMap left xdp side ζ 0) ⁻¹' S =ᵐ[μ]
        sideSeq side left xdp ⁻¹' T := by
  refine ⟨lamLim (gRead side) ⁻¹' S, measurable_lamLim _ hS, ?_⟩
  filter_upwards [ae_beadGood W hμ, lemma_3_6 W μ hμ xdp left] with ζ hg hl
  obtain ⟨p, hp, -⟩ := hl (hpOf ζ 0)
  have hqg := qGeod_eq_some_of_exists_unique xdp left (hl (hpOf ζ 0)) hp
  have h0 : edgeEnd ζ (p 0) false = some 0 := hp.1.1
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  obtain ⟨x, hx, -⟩ := ballOfSub_spec hg _ hD h0
  have := qSideMap_eq_lamLim hg xdp left side hqg hx
  show (qSideMap left xdp side ζ 0 ∈ S) = (lamLim (gRead side) (sideSeq side left xdp ζ) ∈ S)
  rw [this]

theorem prop_3_7_main (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0)
      (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ :=
  prop_3_7_of_identification W μ hμ xdp left (ae_qSideMap_isSome W μ hμ xdp left)
    (fun side S hS => ae_hid W μ hμ xdp left side S hS)

end BipolarBusemann.Internal.Quadrant

end
