module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TMain
public import BipolarBusemann.Internal.Section4.RigidCoreDoneMain
public import BipolarBusemann.Internal.Section4.SliceSFMInside
public import BipolarBusemann.Internal.Section4.Prop18QFinal
public import BipolarBusemann.Internal.Section4.Lemma45DoneMeas
public import BipolarBusemann.Internal.Section4.Lemma45SkelIndep
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.MirrorClassMain
public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.Section4.SliceOuterHout
public import BipolarBusemann.Internal.Section4.Lemma412TMirrorBall
public import BipolarBusemann.Frozen.Anchors.lemma_4_7
public import BipolarBusemann.Frozen.Anchors.prop_3_7

/-!
# Packet S-1, part 1: generic measure-theoretic glue and the `SideMirror` statement

* `SideMirror W xdp left` (verbatim from `review/plans/rest-interface.md`, S1): the shared planar class identity
  (to be proved by the `SideMirror*` worker; here it is only a `Prop` used as a hypothesis).
* `indepFun_of_sides` : independence of two functionals of the left / right sides of the quadrant geodesic.
* `ae_shift0_of_tau1` : an a.s. identity of `Option MapWM`-valued functionals at the shift `τ₁` holds at the shift `0`;
  `ae_shift0_of_tau1_int` is the `(ℕ → ℤ)`-valued version.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

/-- **(S1) SideMirror.**  The right side of `P̄^{q̄}_{x_1}` in `M_{0,∞}(Ψ ξ)` is the mirror of the left side of
the q-most geodesic `P̂` of the quadrant `M̂_{τ₁,∞}(ξ)`. -/
def SideMirror (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, qSideMap (!left) xdp false (shiftSeq (Transport.Psi ξ) 0) 1 =
    (qSideMap left xdp true (Zhat (shiftSeq ξ (tau1Z ξ))) 0).map LocalMap.mirror

theorem indepFun_of_sides (W : Weights) (xdp : XDPKind) (left : Bool)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (G : (ℤ → Step) → β) (H : (ℤ → Step) → γ)
    (φ : Option LocalMap → β) (ψ : Option LocalMap → γ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hG : ∀ᵐ ξ ∂W.lawZ, G ξ = φ (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0))
    (hH : ∀ᵐ ξ ∂W.lawZ, H ξ = ψ (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0)) :
    IndepFun G H W.lawZ := by
  have hA := zl_aemeasurable_Zhat_shift W
  have hq := zl_br1_isQuadrantLaw W
  have h37 := (prop_3_7 W _ hq xdp left).2
  have hLm := aemeasurable_qSideMap_zero W hq xdp left true
  have hRm := aemeasurable_qSideMap_zero W hq xdp left false
  have h1 : IndepFun (φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0)
      (ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) :=
    h37.symm.comp hφ hψ
  have h2 : IndepFun ((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0))
      ((ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) W.lawZ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map ((hφ.comp_aemeasurable hRm).comp_aemeasurable hA)
      ((hψ.comp_aemeasurable hLm).comp_aemeasurable hA)]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hφ.comp_aemeasurable hRm) (hψ.comp_aemeasurable hLm)] at h1
    have ha := hφ.comp_aemeasurable hRm
    have hb := hψ.comp_aemeasurable hLm
    have e1 : W.lawZ.map (fun ω => (((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) ω,
        ((ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) ω)) =
        (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)).map (fun z => ((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) z,
          (ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) z)) :=
      (AEMeasurable.map_map_of_aemeasurable (ha.prodMk hb) hA).symm
    rw [e1, h1, AEMeasurable.map_map_of_aemeasurable ha hA, AEMeasurable.map_map_of_aemeasurable hb hA]
  exact h2.congr (hG.mono fun ξ h => h.symm) (hH.mono fun ξ h => h.symm)

/-- general form: any a.e.-measurable pair of functionals with values in a countably separated measurable space. -/
theorem ae_shift0_of_tau1_gen (W : Weights) {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {f g : (ℕ → Step) → β} (hf : AEMeasurable f W.lawN)
    (hg : AEMeasurable g W.lawN)
    (hd : MeasurableSet {p : β × β | p.1 = p.2})
    (h : ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ (tau1Z ξ)) = g (shiftSeq ξ (tau1Z ξ))) :
    ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ 0) = g (shiftSeq ξ 0) := by
  have hT := aemeasurable_shiftSeq_tau W
  have hmap : W.lawZ.map (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
  have h2 : ∀ᵐ ζ ∂W.lawN, f ζ = g ζ := by
    have := (ae_comp_iff_of_aemeasurable hT (f := fun ζ => (f ζ, g ζ))
      (by rw [hmap]; exact hf.prodMk hg) {p : β × β | p.1 = p.2} hd).1 h
    rwa [hmap] at this
  exact ae_of_ae_map zl_measurable_shift0.aemeasurable (by rw [zl_map_shift0]; exact h2)

/-- an a.s. identity of a.e.-measurable `MapWM`-valued functionals of the one-sided walk, at the shift `τ₁`,
holds at the shift `0` (strong Markov, `map_shiftSeq_tau`). -/
theorem ae_shift0_of_tau1 (W : Weights) {f g : (ℕ → Step) → Option MapWM} (hf : AEMeasurable f W.lawN)
    (hg : AEMeasurable g W.lawN)
    (h : ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ (tau1Z ξ)) = g (shiftSeq ξ (tau1Z ξ))) :
    ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ 0) = g (shiftSeq ξ 0) :=
  ae_shift0_of_tau1_gen W hf hg measurableSet_diagonal h

/-- the `(ℕ → ℤ)`-valued version of `ae_shift0_of_tau1`. -/
theorem ae_shift0_of_tau1_int (W : Weights) {f g : (ℕ → Step) → ℕ → ℤ} (hf : AEMeasurable f W.lawN)
    (hg : AEMeasurable g W.lawN)
    (h : ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ (tau1Z ξ)) = g (shiftSeq ξ (tau1Z ξ))) :
    ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ 0) = g (shiftSeq ξ 0) :=
  ae_shift0_of_tau1_gen W hf hg measurableSet_diagonal h

end BipolarBusemann.Internal.Section4
