/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18YMain
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Provider for `BipolarBusemann.prop_1_8_exists_y`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_exists_y.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Almost surely the vertices `y_k` exist and lie in `M̂_{0,∞}` (Lemma 4.13 Property 2, Lemma 4.2), the Busemann
function along them exists and is unique (QB1 for the quadrant map, transported by BR2+), the right boundary is an
admissible sequence (F2), and the measurable version is the explicit functional `busLimY` (QB2).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Proposition 1.8, existence along `{y_k}`, with exactly the statement of the anchor. -/
theorem prop_1_8_exists_y (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.yVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → BipolarBusemann.Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
        (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.yVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
        (fun k => Y ξ k.1.toNat) := by
  have h := BipolarBusemann.Internal.Section4.ae_prop18_y W xdp
  exact ⟨h.mono fun ξ hξ => hξ.1,
    fun ξ k => BipolarBusemann.Internal.Section4.busLimY xdp (BipolarBusemann.shiftSeq ξ 0) k,
    BipolarBusemann.Internal.Section4.measurable_busLimY_shift xdp 0, h.mono fun ξ hξ => hξ.2⟩

end BipolarBusemann.Internal
