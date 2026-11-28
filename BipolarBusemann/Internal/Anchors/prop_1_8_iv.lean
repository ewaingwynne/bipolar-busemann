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
import BipolarBusemann.Internal.Section4.Prop18BMain

/-!
# Provider for `BipolarBusemann.prop_1_8_iv`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_iv.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Two positive-probability quadrant cylinder events for `Zhat (shiftSeq ξ 0)`: the first bead is a single edge (then
`y_1 = x_1` and `Y(1) = -1`), and the first bead is a single face `(a, b)` with `ω_{a,b} ≠ 0`, `a < b` (LDP) resp.
`a > b` (SDP), where `y_1` is the first interior vertex of the left boundary and `Y(1) ≠ -1`.
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Proposition 1.8(iv), with exactly the statement of the anchor. -/
theorem prop_1_8_iv (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind)
    (Y : (ℤ → BipolarBusemann.Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.yVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
      (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} :=
  BipolarBusemann.Internal.Section4.p18_iv W xdp Y hY hB

end BipolarBusemann.Internal
