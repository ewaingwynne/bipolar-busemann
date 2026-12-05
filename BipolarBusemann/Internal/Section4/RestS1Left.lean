module

public import BipolarBusemann.Internal.Section4.RestS1Glue
import BipolarBusemann.Internal.Section4.BallDetH1CShift

/-!
# Packet S-1, part 3: left-side determination of `H` and of `Y = bdPhi`

Both are conditional on `SideMirror` (and, for `H`, on `HTransport`), taken as hypotheses.

* `aemeasurable_qSide_Zhat_lawN` : `ζ ↦ qSideMap left xdp side (Zhat ζ) 0` is `lawN`-a.e. measurable.
* `ae_sliceH_left_fn` (N3) : `H_{d+1}` is a function of the left side of the quadrant geodesic `P̂`.
* `ae_bdPhi_left_fn` (N1) : `bdPhi` is a function of the left side of `P̂`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

theorem aemeasurable_qSide_Zhat_lawN (W : Weights) (xdp : XDPKind) (left side : Bool) :
    AEMeasurable (fun ζ : ℕ → Step => qSideMap left xdp side (Zhat ζ) 0) W.lawN := by
  have hq := zl_br1_isQuadrantLaw W
  have hm := aemeasurable_qSideMap_zero W hq xdp left side
  have hZ := zl_measurable_ZhatT W
  have hμ : W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) = W.lawN.map ZlZhatT := by
    rw [← zl_map_shift0 W, Measure.map_map hZ zl_measurable_shift0]
    refine Measure.map_congr ?_
    filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO
    have hG : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hO, hR_of_oscZ hO⟩
    simp [ZlZhatT, hG]
  rw [hμ] at hm
  refine (hm.comp_aemeasurable hZ.aemeasurable).congr ?_
  filter_upwards [zl_ae_goodSeq W] with ζ hG
  simp [ZlZhatT, hG]

theorem ae_sliceH_left_fn (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left)
    (hS : SideMirror W xdp left) :
    ∃ ΨH : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΨH d)) ∧ ∀ᵐ ξ ∂W.lawZ, ∀ d : ℕ,
      sliceH left xdp (shiftSeq ξ 0) (d + 1) = ΨH d (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0) := by
  obtain ⟨ΦL, ΦR, -, hΦR, h⟩ := slices_determined W.dual xdp (!left)
  refine ⟨fun d o => (ΦR d (o.map LocalMap.mirror)).map MapWM.mirror, fun d => ?_, ?_⟩
  · refine MapWM.measurable_optionMap_mirror.comp ((hΦR d).comp ?_)
    exact fun s hs => LocalMap.measurable_mirror hs
  have hΨ := Transport.aemeasurable_Psi W
  have hD : ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, ∀ d : ℕ, sliceG (!left) xdp (shiftSeq (Transport.Psi ξ) 0) (m + 1 + d) =
      ΦR d (qSideMap (!left) xdp false (shiftSeq (Transport.Psi ξ) 0) m) :=
    ae_of_ae_map hΨ (p := fun η => ∀ m : ℤ, ∀ d : ℕ, sliceG (!left) xdp (shiftSeq η 0) (m + 1 + d) =
      ΦR d (qSideMap (!left) xdp false (shiftSeq η 0) m)) (by
      rw [Transport.coup_law]
      filter_upwards [h] with η hη m d using (hη m).2 d)
  refine ae_all_iff.2 fun d => ?_
  refine ae_shift0_of_tau1 W (f := fun ζ => sliceH left xdp ζ (d + 1))
    (g := fun ζ => (ΦR d ((qSideMap left xdp true (Zhat ζ) 0).map LocalMap.mirror)).map MapWM.mirror)
    (aemeasurable_sliceH_lawN W xdp left (d + 1)) ?_ ?_
  · have hm : Measurable (fun o : Option LocalMap =>
        (ΦR d (o.map LocalMap.mirror)).map MapWM.mirror) := by
      refine MapWM.measurable_optionMap_mirror.comp ((hΦR d).comp ?_)
      exact fun s hs => LocalMap.measurable_mirror hs
    exact hm.comp_aemeasurable (aemeasurable_qSide_Zhat_lawN W xdp left true)
  · filter_upwards [hT, hS, hD] with ξ ht hs hd
    have := ht ⟨d + 1, Nat.succ_pos d⟩
    simp only [PNat.mk_coe] at this
    rw [this]
    have e := hd 1 d
    have hi : (((d + 1 : ℕ) : ℤ) + 1) = 1 + 1 + (d : ℤ) := by push_cast; ring
    rw [hi, e, hs]

theorem ae_bdPhi_left_fn (W : Weights) (xdp : XDPKind) (left : Bool) (hS : SideMirror W xdp left) :
    ∃ Θ : Option LocalMap → ℕ → ℤ, Measurable Θ ∧ ∀ᵐ ξ ∂W.lawZ,
      bdPhi xdp (Zhat (shiftSeq ξ 0)) = Θ (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0) := by
  obtain ⟨ΦL, ΦR, -, hΦR, h⟩ := slices_determined W.dual xdp (!left)
  have hmir : Measurable (fun o : Option LocalMap => o.map LocalMap.mirror) :=
    fun s hs => LocalMap.measurable_mirror hs
  refine ⟨fun o j => ∑ i ∈ Finset.range j, sliceIncr ((i : ℤ) + 2) (ΦR i (o.map LocalMap.mirror)),
    ?_, ?_⟩
  · refine measurable_pi_iff.2 fun j => Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_sliceIncr _).comp ((hΦR i).comp hmir)
  have hΨ := Transport.aemeasurable_Psi W
  have hE : ∀ᵐ ξ ∂W.lawZ, ∀ j : ℕ, busLim xdp (shiftSeq (Transport.Psi ξ) 0) ((j : ℤ) + 1) -
      busLim xdp (shiftSeq (Transport.Psi ξ) 0) 1 =
      ∑ i ∈ Finset.range j, sliceIncr ((i : ℤ) + 2)
        (ΦR i (qSideMap (!left) xdp false (shiftSeq (Transport.Psi ξ) 0) 1)) := by
    refine ae_of_ae_map hΨ (p := fun η => ∀ j : ℕ, busLim xdp (shiftSeq η 0) ((j : ℤ) + 1) -
      busLim xdp (shiftSeq η 0) 1 = ∑ i ∈ Finset.range j, sliceIncr ((i : ℤ) + 2)
        (ΦR i (qSideMap (!left) xdp false (shiftSeq η 0) 1))) ?_
    rw [Transport.coup_law]
    filter_upwards [ae_thm16 W.dual xdp, ae_increment_eq_slice W.dual xdp (!left), h] with η h16 hi hη j
    have hU := hi _ h16.2
    induction j with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have := hU (((n : ℤ) + 1) + 1)
      rw [add_sub_cancel_right] at this
      have e2 := (hη 1).2 n
      have hi' : ((n : ℤ) + 1 + 1) = 1 + 1 + (n : ℤ) := by ring
      rw [hi', e2] at this
      push_cast
      have hh : ((n : ℤ) + 2) = 1 + 1 + n := by ring
      rw [hh, ← this]
      ring_nf
  have hfm : AEMeasurable (fun ζ : ℕ → Step => bdPhi xdp (Zhat ζ)) W.lawN := by
    refine ((measurable_bdPhi xdp).comp (zl_measurable_ZhatT W)).aemeasurable.congr ?_
    filter_upwards [zl_ae_goodSeq W] with ζ hG
    simp [ZlZhatT, hG]
  have hgm : AEMeasurable (fun ζ : ℕ → Step => (fun o : Option LocalMap => fun j : ℕ =>
      ∑ i ∈ Finset.range j, sliceIncr ((i : ℤ) + 2) (ΦR i (o.map LocalMap.mirror)))
      (qSideMap left xdp true (Zhat ζ) 0)) W.lawN := by
    have hm : Measurable (fun o : Option LocalMap => fun j : ℕ =>
        ∑ i ∈ Finset.range j, sliceIncr ((i : ℤ) + 2) (ΦR i (o.map LocalMap.mirror))) :=
      measurable_pi_iff.2 fun j => Finset.measurable_sum _ fun i _ =>
        (measurable_sliceIncr _).comp ((hΦR i).comp hmir)
    exact hm.comp_aemeasurable (aemeasurable_qSide_Zhat_lawN W xdp left true)
  refine ae_shift0_of_tau1_int W hfm hgm ?_
  filter_upwards [qm_bus_ae W xdp, hE, hS] with ξ hq he hs
  funext j
  rw [hq j, he j, hs]

end BipolarBusemann.Internal.Section4
