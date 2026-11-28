/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictLaw
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx

/-!
# Provider for `BipolarBusemann.prop_1_8_law_z`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_law_z.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Almost surely a Busemann function of `M_{0,∞}` along `y_k` (resp. `z_k`) is the quadrant functional `bdPhi` of
the quadrant map `Zhat (shiftSeq ξ 0)` (resp. `Zhat (shiftSeq ξ τ_{-1})`): the left boundary of the quadrant maps
onto the leftmost paths of `M_{0,∞}` (`BdCore*`, `BdDict*`), the quadrant has a Busemann function along every
family of created vertices (QB1), transported to `M_{0,∞}` by BR2+, and Busemann functions are unique given
an admissible sequence.  The two quadrant maps have the same law (`law_hat_tau`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory ProbabilityTheory

/-- Proposition 1.8, last claim, with exactly the statement of the anchor. -/
theorem prop_1_8_law_z (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind)
    (Y : (ℤ → BipolarBusemann.Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.yVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
      (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → BipolarBusemann.Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
      (BipolarBusemann.shiftSeq ξ 0) (fun k => BipolarBusemann.zVtx (BipolarBusemann.shiftSeq ξ 0) k.toNat)
      (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ :=
  BipolarBusemann.Internal.Section4.bd_law_z W xdp Y hY hBY Y₁ hY₁ hBY₁

end BipolarBusemann.Internal
