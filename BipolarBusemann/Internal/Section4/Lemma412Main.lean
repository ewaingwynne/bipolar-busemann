module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Frozen.Quadrant.sliceH
public import BipolarBusemann.Internal.Section4.Lemma412Mirror
public import BipolarBusemann.Internal.Section4.Lemma412Law
public import BipolarBusemann.Internal.Section4.Lemma412Meas
public import BipolarBusemann.Internal.Section4.GeoRoot
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Internal.Section4.SliceOuterLate
public import BipolarBusemann.Internal.Transport.Coupling

/-!
# `lemma_4_12` (packet T6bF-pre), part 3: conditional assembly

`Lemma47Stmt W xdp left` is, word for word, the statement of `lemma_4_7` (it is only used as a hypothesis; the
anchor `lemma_4_7` is not imported).

`lemma_4_12_of_parts` (conditional helper, distinct name) is exactly the frozen conclusion of `lemma_4_12`, from

* `h47 : Lemma47Stmt W xdp left` and `h47' : Lemma47Stmt W.dual xdp (!left)`;
* `hT`, the pathwise **mirror transport of the H slices**, in its corrected form: along the coupling `ξ ↦ Ψ ξ` the
  slice `H^q_k` of `M_{τ₁,∞}(ξ)` (shift by the time `τ₁ = tau1Z ξ`, NOT the shift `0`) is the `MapWM.mirror` of the
  slice `G^{q̄}_{k+1}` of `M_{0,∞}(Ψ ξ)` (the index shift `+1`: the left boundary `y_j` of `M̂_{τ₁,∞}(ξ)` is carried to
  `x_{j+1}` of `Ψ ξ`, `qm_bus_det`);
* (no measurability hypothesis: `aemeasurable_sliceH_lawN` proves that `ζ ↦ sliceH left xdp ζ k` is a.e.
  measurable for the one-sided walk law; it moves a.s. statements and laws from the shift `τ₁` to the shift `0`
  by the strong Markov property `map_shiftSeq_tau`);
* `hGH`, the independence conjunct `G ⟂ H` (from the side argument).

`ae_sliceH_isSome_of_transport` is the existence part from `hT` and `ae_sliceG_isSome` at `W.dual`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The statement of `lemma_4_7` at `(W, xdp, left)`, used only as a hypothesis. -/
def Lemma47Stmt (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ)

/-- The corrected mirror transport of the `H` slices (see the module docstring). -/
def HTransport (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, sliceH left xdp (shiftSeq ξ (tau1Z ξ)) (k : ℕ) =
    (sliceG (!left) xdp (shiftSeq (Transport.Psi ξ) 0) (((k : ℕ) : ℤ) + 1)).map MapWM.mirror

/-- The mirror transport of the `H` slices of the quadrant map `M̂_{τ₁,∞}(ξ)` (the form in which the isomorphism of
`qm_bus_det` acts): `H^q_k(Ẑ(shiftSeq ξ τ₁))` is the mirror of `G^{q̄}_{k+1}(Ψ ξ)`. -/
def HTransportQuad (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, sliceH left xdp (Zhat (shiftSeq ξ (tau1Z ξ))) (k : ℕ) =
    (sliceG (!left) xdp (shiftSeq (Transport.Psi ξ) 0) (((k : ℕ) : ℤ) + 1)).map MapWM.mirror

/-- The comparison of the `H` slices of `M_{0,∞}` and of the quadrant map `M̂_{0,∞}` (Lemma 4.2 for `y_k`). -/
def HQuadCompare (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ζ ∂W.lawN, ∀ k : ℕ+, sliceH left xdp ζ (k : ℕ) = sliceH left xdp (Zhat ζ) (k : ℕ)

/-- `HTransport` splits into the quadrant transport and the quadrant comparison (shifted by `ae_all_shift`). -/
theorem hTransport_of_quadrant (W : Weights) (xdp : XDPKind) (left : Bool)
    (hq : HTransportQuad W xdp left) (hc : HQuadCompare W xdp left) : HTransport W xdp left := by
  filter_upwards [hq, ae_all_shift W hc] with ξ h1 h2 k
  rw [h2 (tau1Z ξ) k, h1 k]

theorem aemeasurable_shiftSeq_tau (W : Weights) :
    AEMeasurable (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) W.lawZ :=
  ((measurable_shiftTau (isCoordStoppingTime_tauStop 1)).comp zl_measurable_shift0).aemeasurable.congr
    ((ae_shiftSeq_tauZ W 1).mono fun _ h => h.symm)

/-- Existence of the slices `H^q_k` from the transport and `ae_sliceG_isSome` at `W.dual`. -/
theorem ae_sliceH_isSome_of_transport (W : Weights) (xdp : XDPKind) (left : Bool)
    (hT : HTransport W xdp left)
    : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome := by
  have hΨ := Transport.aemeasurable_Psi W
  have hG : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG (!left) xdp (shiftSeq (Transport.Psi ξ) 0) k).isSome :=
    ae_of_ae_map hΨ (by rw [Transport.coup_law]; exact ae_sliceG_isSome W.dual xdp (!left))
  have h1 : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceH left xdp (shiftSeq ξ (tau1Z ξ)) (k : ℕ)).isSome := by
    filter_upwards [hT, hG] with ξ ht hg k
    rw [ht k]
    simpa using hg (((k : ℕ) : ℤ) + 1)
  have hg1 := aemeasurable_shiftSeq_tau W
  have hmap : W.lawZ.map (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
  have hmeasH : ∀ k : ℕ+, AEMeasurable (fun ζ : ℕ → Step => sliceH left xdp ζ (k : ℕ)) W.lawN :=
    fun k => aemeasurable_sliceH_lawN W xdp left k
  have h2 : ∀ᵐ ζ ∂W.lawN, ∀ k : ℕ+, (sliceH left xdp ζ (k : ℕ)).isSome := by
    rw [ae_all_iff]
    intro k
    have := (ae_comp_iff_of_aemeasurable hg1 (f := fun ζ : ℕ → Step => sliceH left xdp ζ (k : ℕ))
      (by rw [hmap]; exact hmeasH k) {o : Option MapWM | o.isSome} (MeasurableSpace.measurableSet_top)).1
        (h1.mono fun ξ h => h k)
    rwa [hmap] at this
  have hg0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) := zl_measurable_shift0
  exact ae_of_ae_map hg0.aemeasurable (by rw [zl_map_shift0]; exact h2)

/-- **`lemma_4_12` from its parts** (conditional helper; the conclusion is exactly the frozen statement). -/
theorem lemma_4_12_of_parts (W : Weights) (xdp : XDPKind) (left : Bool)
    (h47 : Lemma47Stmt W xdp left) (h47' : Lemma47Stmt W.dual xdp (!left))
    (hT : HTransport W xdp left)
    (hGH : IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧
      (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ := by
  have hinj : Function.Injective (fun k : ℕ+ => ((k : ℕ) : ℤ)) := fun a b h => by
    have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
    exact PNat.coe_injective (by exact_mod_cast h')
  have hinj1 : Function.Injective (fun k : ℕ+ => ((k : ℕ) : ℤ) + 1) := fun a b h => by
    have h' : ((a : ℕ) : ℤ) + 1 = ((b : ℕ) : ℤ) + 1 := h
    exact PNat.coe_injective (by omega)
  have hex := ae_sliceH_isSome_of_transport W xdp left hT
  refine ⟨?_, ⟨h47.2.1.precomp hinj, fun k => h47.2.2.1 _ (by exact_mod_cast k.pos)⟩, ?_, hGH⟩
  · filter_upwards [h47.1, hex] with ξ hg hh k
    exact ⟨hg _, hh k⟩
  · -- the family `H`
    set P := W.lawZ with hP
    have hΨ := Transport.aemeasurable_Psi W
    have hmapΨ : P.map Transport.Psi = W.dual.lawZ := Transport.coup_law W
    -- the mirrored `G`-slices of `W.dual`
    let Θ : ℕ+ → (ℤ → Step) → Option MapWM := fun k η =>
      (sliceG (!left) xdp (shiftSeq η 0) (((k : ℕ) : ℤ) + 1)).map MapWM.mirror
    have hΘi : iIndepFun Θ W.dual.lawZ :=
      (h47'.2.1.precomp hinj1).comp (fun _ => Option.map MapWM.mirror) (fun _ => MapWM.measurable_optionMap_mirror)
    have hΘd : ∀ k : ℕ+, IdentDistrib (Θ k) (Θ 1) W.dual.lawZ W.dual.lawZ := fun k =>
      ((h47'.2.2.1 (((k : ℕ) : ℤ) + 1) (by have := k.pos; omega)).trans
        (h47'.2.2.1 ((((1 : ℕ+) : ℕ) : ℤ) + 1) (by have := (1 : ℕ+).pos; omega)).symm).comp
        MapWM.measurable_optionMap_mirror
    have hΘm : ∀ k : ℕ+, AEMeasurable (Θ k) (P.map Transport.Psi) := fun k => by
      rw [hmapΨ]; exact (hΘd k).aemeasurable_fst
    -- pull back to `ξ`
    have hΘiP : iIndepFun (fun k ξ => Θ k (Transport.Psi ξ)) P :=
      (iIndepFun_comp_iff hΨ hΘm).2 (by rw [hmapΨ]; exact hΘi)
    have hΘdP : ∀ k : ℕ+, IdentDistrib (fun ξ => Θ k (Transport.Psi ξ)) (fun ξ => Θ 1 (Transport.Psi ξ)) P P :=
      fun k => (identDistrib_comp_iff hΨ (hΘm k) (hΘm 1)).2 (by rw [hmapΨ]; exact hΘd k)
    -- the `H` slices at the shift `τ₁`
    have hmeasH : ∀ k : ℕ+, AEMeasurable (fun ζ : ℕ → Step => sliceH left xdp ζ (k : ℕ)) W.lawN :=
      fun k => aemeasurable_sliceH_lawN W xdp left k
    have hg1 := aemeasurable_shiftSeq_tau W
    have hmap : P.map (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
    have hae : ∀ k : ℕ+, (fun ξ : ℤ → Step => sliceH left xdp (shiftSeq ξ (tau1Z ξ)) (k : ℕ)) =ᵐ[P]
        fun ξ => Θ k (Transport.Psi ξ) := fun k => by
      filter_upwards [hT] with ξ h using h k
    have hHi : iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ (tau1Z ξ)) (k : ℕ)) P :=
      (iIndepFun_congr (fun k => hae k)).2 hΘiP
    have hmeas1 : ∀ k : ℕ+, AEMeasurable (fun ζ : ℕ → Step => sliceH left xdp ζ (k : ℕ))
        (P.map (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ))) := fun k => by rw [hmap]; exact hmeasH k
    have hνi : iIndepFun (fun (k : ℕ+) (ζ : ℕ → Step) => sliceH left xdp ζ (k : ℕ)) W.lawN := by
      rw [← hmap]; exact (iIndepFun_comp_iff hg1 hmeas1).1 hHi
    have hg0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) := zl_measurable_shift0
    have hmeas0 : ∀ k : ℕ+, AEMeasurable (fun ζ : ℕ → Step => sliceH left xdp ζ (k : ℕ))
        (P.map (fun ξ : ℤ → Step => shiftSeq ξ 0)) := fun k => by rw [zl_map_shift0]; exact hmeasH k
    refine ⟨(iIndepFun_comp_iff hg0.aemeasurable hmeas0).2 (by rw [zl_map_shift0]; exact hνi), fun k => ?_⟩
    have hdd : IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ (tau1Z ξ)) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ (tau1Z ξ)) ((1 : ℕ+) : ℕ)) P P :=
      identDistrib_congr_ae (hae k).symm (hae 1).symm (hΘdP k)
    have hd1 := (identDistrib_comp_iff hg1 (hmeas1 k) (hmeas1 1)).1 hdd
    rw [hmap] at hd1
    exact (identDistrib_comp_iff hg0.aemeasurable (hmeas0 k) (hmeas0 1)).2 (by rw [zl_map_shift0]; exact hd1)

/-- `lemma_4_12` from the quadrant transport and the quadrant comparison. -/
theorem lemma_4_12_of_quadrant_parts (W : Weights) (xdp : XDPKind) (left : Bool)
    (h47 : Lemma47Stmt W xdp left) (h47' : Lemma47Stmt W.dual xdp (!left))
    (hq : HTransportQuad W xdp left) (hc : HQuadCompare W xdp left)
    (hGH : IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧
      (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ :=
  lemma_4_12_of_parts W xdp left h47 h47' (hTransport_of_quadrant W xdp left hq hc) hGH

end BipolarBusemann.Internal.Section4

end

end
