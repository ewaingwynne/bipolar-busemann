module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TMirrorBall
public import BipolarBusemann.Internal.Section4.Lemma412Main
public import BipolarBusemann.Internal.Section4.Lemma412QMain
public import BipolarBusemann.Internal.Section4.SliceClassCond

/-!
# `HTransportQuad` (packet T6bF-2), part T4: the split of the slice transport

`HTransportQuad` (`Lemma412Main`) is the conjunction of

* `HQuadMirror`: the quadrant-to-quadrant mirror transport
  `H_k(M̂_{τ₁}(ξ)) = mirror (G^{q̄}_k(M̂_{τ̄₁}(Ψ ξ)))`;
* `HGReindex W.dual`: the index shift `G_k(M̂_{τ̄₁}(η)) = G_{k+1}(M_{0,∞}(η))`, as an almost sure statement for
  the walk `η` of `W.dual` (the `G`-analogue of `HQuadCompare`, with the shift `τ̄₁` and `qm_y_x_index`);

`hTransportQuad_of_parts` is the (proved) combination.  `sliceMap_mirror_of_mirrorRestrPartIso` is the class
form of the mirror transport in the exact shape consumed by `HQuadMirror` (a corollary of
`ofRel_ksubDM_mirror_congr`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The quadrant-to-quadrant mirror transport of the slices (`η = Ψ ξ`, `τ̄₁ = tau1Z η`). -/
def HQuadMirror (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, sliceH left xdp (Zhat (shiftSeq ξ (tau1Z ξ))) (k : ℕ) =
    (sliceG (!left) xdp (Zhat (shiftSeq (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)))) ((k : ℕ) : ℤ)).map
      MapWM.mirror

/-- The re-indexing of the slices `G_k` of the quadrant map `M̂_{τ₁}(η)` as slices `G_{k+1}` of `M_{0,∞}(η)`. -/
def HGReindex (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ η ∂W.lawZ, ∀ k : ℕ+, sliceG left xdp (Zhat (shiftSeq η (tau1Z η))) ((k : ℕ) : ℤ) =
    sliceG left xdp (shiftSeq η 0) (((k : ℕ) : ℤ) + 1)

/-- **`HTransportQuad` from its two parts.** -/
theorem hTransportQuad_of_parts (W : Weights) (xdp : XDPKind) (left : Bool)
    (hq : HQuadMirror W xdp left) (hg : HGReindex W.dual xdp (!left)) : HTransportQuad W xdp left := by
  have hΨ := Transport.aemeasurable_Psi W
  have hG : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      sliceG (!left) xdp (Zhat (shiftSeq (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)))) ((k : ℕ) : ℤ) =
        sliceG (!left) xdp (shiftSeq (Transport.Psi ξ) 0) (((k : ℕ) : ℤ) + 1) :=
    ae_of_ae_map hΨ (by rw [Transport.coup_law]; exact hg)
  filter_upwards [hq, hG] with ξ h1 h2 k
  rw [h1 k, h2 k]

/-- **The class form of the mirror transport of slices.**  Let `E`, `E'` be the edge sets of two slices
(`sliceDSet`) inside the side maps `D0`, `D0'`, rooted at `e`, `e'`.  If at late stages there are mirror
`RestrPartIso`s of radius `R > r` which correspond `E` with `E'` within the reach `R`, the slice edges lie within
the reach `r`, and the marked darts correspond, then the class of the second slice, marked at `o' ^^^ 1`, is the
`MapWM.mirror` of the class of the first slice marked at `o`. -/
theorem sliceMap_mirror_of_mirrorRestrPartIso {ζ ζ' : ℕ → Step} {p q p' q' : ℕ → ℕ} {θ θ' : ℕ × ℕ}
    {Rg Rg' D0 D0' : Set ℕ} {e e' o o' r R : ℕ} (hrR : r + 1 ≤ R)
    (hE : sliceDSet ζ p q θ Rg ⊆ D0) (hE' : sliceDSet ζ' p' q' θ' Rg' ⊆ D0')
    (hreach : ∀ᶠ k in atTop, ∀ e0 ∈ sliceDSet ζ p q θ Rg,
      ∃ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) r d ∧ d / 2 = e0)
    (hreach' : ∀ᶠ k in atTop, ∀ e0 ∈ sliceDSet ζ' p' q' θ' Rg',
      ∃ d, SideReachId (stageN ζ' k) D0' ∅ (2 * e') r d ∧ d / 2 = e0)
    (hiso : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso R (stageN ζ k) (stageN ζ' k') D0 ∅ D0' ∅ (2 * e) (2 * e') f ∧
      (∀ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) R d →
        (d / 2 ∈ sliceDSet ζ p q θ Rg ↔ f d / 2 ∈ sliceDSet ζ' p' q' θ' Rg')) ∧
      SideReachId (stageN ζ k) D0 ∅ (2 * e) R o ∧ f o = o') :
    sliceMap ζ' p' q' θ' Rg' (o' ^^^ 1) = (sliceMap ζ p q θ Rg o).map MapWM.mirror :=
  ofRel_ksubDM_mirror_congr hrR hE hE' hreach hreach' hiso

/-- **`lemma_4_12` from `lemma_4_7` (at `W` and `W.dual`), the two slice-transport parts and `G ⟂ H`**
(conditional helper, distinct name; `HQuadCompare` is proved unconditionally, `hQuadCompare`). -/
theorem lemma_4_12_of_slice_parts (W : Weights) (xdp : XDPKind) (left : Bool)
    (h47 : Lemma47Stmt W xdp left) (h47' : Lemma47Stmt W.dual xdp (!left))
    (hq : HQuadMirror W xdp left) (hg : HGReindex W.dual xdp (!left))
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
  lemma_4_12_of_quadrant_parts W xdp left h47 h47' (hTransportQuad_of_parts W xdp left hq hg)
    (hQuadCompare W xdp left) hGH

end BipolarBusemann.Internal.Section4

end
