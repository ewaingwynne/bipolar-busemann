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
import BipolarBusemann.Frozen.Anchors.thm_1_7_i
import BipolarBusemann.Internal.Section4.Prop18QFinal

/-!
# Provider for `BipolarBusemann.prop_1_8_i`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_1_8_i.lean`.

By the mirror coupling the increments of `Y` along `y_k` have the law of the increments of the Busemann function of
`M_{0,∞}` for the dual weights along `x_k` (`qm_law`), so the sealed `thm_1_7_i` at `W.dual` gives the claim
(`prop_1_8_i_of_thm17`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory ProbabilityTheory BipolarBusemann

/-- Proposition 1.8(i), with exactly the statement of the anchor. -/
theorem prop_1_8_i (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ :=
  BipolarBusemann.Internal.Section4.prop_1_8_i_of_thm17 W xdp Y hY hB
    (fun X hX hBX => BipolarBusemann.thm_1_7_i W.dual xdp X hX hBX)

end BipolarBusemann.Internal
