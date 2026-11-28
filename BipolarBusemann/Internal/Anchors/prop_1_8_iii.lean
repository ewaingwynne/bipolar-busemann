/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
import BipolarBusemann.Internal.Section4.Prop18BIncr

/-!
# Provider for `BipolarBusemann.prop_1_8_iii`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_iii.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The right boundary is an admissible sequence (`ae_east_admissible_tails`, each `y_k` is a tail of an active edge),
and `y_{k-1} → y_k` is an edge of the leftmost path `β_0` (`yVtx_eq_bvtx`), so the distance step along one edge
(`t17_dist_edge`) bounds the increments (`ae_prop18_iii`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Proposition 1.8(iii), with exactly the statement of the anchor. -/
theorem prop_1_8_iii (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind)
    (Y : (ℤ → BipolarBusemann.Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.yVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
      (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = BipolarBusemann.XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧
        (xdp = BipolarBusemann.XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) := by
  filter_upwards [BipolarBusemann.Internal.Section4.ae_prop18_iii W xdp, hB] with ξ h hb
  exact h (Y ξ) hb

end BipolarBusemann.Internal
