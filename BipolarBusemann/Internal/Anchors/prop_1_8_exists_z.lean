/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictZ
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Infinite.zVtx

/-!
# Provider for `BipolarBusemann.prop_1_8_exists_z`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_exists_z.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Almost surely every vertex `z_k` exists (`ae_zVtx_isSome`: the leftmost path of `M_{0,∞}` from `x_{-1}` is the
image of the left boundary of the quadrant map `M(ẑ)`, `BdCore*`/`BdDict*`), so `prop18_z_unconditional`
(QB1 for the quadrant, transported by BR2+) gives the Busemann function along `z_k` and its measurable
version `busLimZ`.
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Proposition 1.8, existence along `{z_k}`, with exactly the statement of the anchor. -/
theorem prop_1_8_exists_z (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.zVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → BipolarBusemann.Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
        (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.zVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
        (fun k => Y₁ ξ k.1.toNat) := by
  have h := BipolarBusemann.Internal.Section4.prop18_z_unconditional W xdp
  exact ⟨h.mono fun ξ hξ => hξ.1,
    fun ξ k => BipolarBusemann.Internal.Section4.busLimZ xdp (BipolarBusemann.shiftSeq ξ 0) k,
    BipolarBusemann.Internal.Section4.measurable_busLimZ_shift xdp 0, h.mono fun ξ hξ => hξ.2⟩

end BipolarBusemann.Internal
