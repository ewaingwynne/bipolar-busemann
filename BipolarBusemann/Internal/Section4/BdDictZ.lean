module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictLB
public import BipolarBusemann.Internal.Section4.Prop18YZ

/-!
# Z (packet BD-CORE): every `z_k` exists, and Proposition 1.8 along `z_k` unconditionally
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory

theorem ae_zVtx_isSome (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, (zVtx (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_lb_z W, ae_tauK_isSome W] with ξ hlb htau k
  obtain ⟨n, hn⟩ := htau (-1)
  obtain ⟨a, -, -, hz⟩ := hlb n hn k
  rw [hz]; rfl

/-- Almost surely the Busemann function along `z_k` exists and is `busLimZ` (unconditional form of
`ae_prop18_z_of_exists`). -/
theorem prop18_z_unconditional (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ,
    BusemannExistsAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) ∧
    BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => busLimZ X (shiftSeq ξ 0) k.1.toNat) :=
  ae_prop18_z_of_exists W X (ae_zVtx_isSome W)

end BipolarBusemann.Internal.Section4

end
