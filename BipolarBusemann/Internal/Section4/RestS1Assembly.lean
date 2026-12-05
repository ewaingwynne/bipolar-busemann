module

public import BipolarBusemann.Internal.Section4.RestS1Glue
public import BipolarBusemann.Internal.Section4.RestS1Right
public import BipolarBusemann.Internal.Section4.RestS1Left

/-!
# Packet S-1, part 4: conditional assemblies of `lemma_4_12` and `prop_1_8_v`

These have distinct names from the anchors: `lemma_4_12_final` and `prop_1_8_v_final`.  They are conditional only on
`hS : SideMirror W xdp left` and (for `lemma_4_12_final`) `hT : HTransport W xdp left`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

/-- `G ⟂ H` (the last conjunct of `lemma_4_12`). -/
theorem hGH (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left)
    (hS : SideMirror W xdp left) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ := by
  obtain ⟨ΦR, hΦ, hG⟩ := ae_sliceG_right_fn W xdp left
  obtain ⟨ΨH, hΨ, hH⟩ := ae_sliceH_left_fn W xdp left hT hS
  refine indepFun_of_sides W xdp left _ _ (fun o (k : ℕ+) => ΦR ((k : ℕ) - 1) o)
    (fun o (k : ℕ+) => ΨH ((k : ℕ) - 1) o)
    (measurable_pi_iff.2 fun k => hΦ _) (measurable_pi_iff.2 fun k => hΨ _) ?_ ?_
  · filter_upwards [hG] with ξ h
    funext k
    have := h ((k : ℕ) - 1)
    have e : (((k : ℕ) - 1 : ℕ) : ℤ) + 1 = ((k : ℕ) : ℤ) := by have := k.pos; omega
    rwa [e] at this
  · filter_upwards [hH] with ξ h
    funext k
    have := h ((k : ℕ) - 1)
    rwa [Nat.sub_add_cancel k.pos] at this

/-- **`lemma_4_12`** from `lemma_4_7` (sealed), `HTransport`, `SideMirror`. -/
theorem lemma_4_12_final (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left)
    (hS : SideMirror W xdp left) :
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
  lemma_4_12_of_parts W xdp left (lemma_4_7 W xdp left) (lemma_4_7 W.dual xdp (!left)) hT
    (hGH W xdp left hT hS)

/-- **`prop_1_8_v`** from the side determinations of `X|ℕ` and `Y`. -/
theorem prop_1_8_v_final (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hS : SideMirror W xdp true) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by
  obtain ⟨ΘY, hΘY, hY'⟩ := ae_bdPhi_left_fn W xdp true hS
  obtain ⟨ΘX, hΘX, hX'⟩ := ae_busX_right_fn W xdp true
  have hYb := ae_Y_eq_bdPhi W xdp Y hBY
  refine (indepFun_of_sides W xdp true (fun ξ (k : ℕ) => X ξ k) (fun ξ (k : ℕ) => Y ξ k) ΘX ΘY hΘX hΘY
    ?_ ?_).symm
  · filter_upwards [hBX, hX'] with ξ hb h
    funext k
    exact h (fun k => X ξ k) hb k
  · filter_upwards [hYb, hY'] with ξ h1 h2
    rw [h1, h2]

end BipolarBusemann.Internal.Section4
