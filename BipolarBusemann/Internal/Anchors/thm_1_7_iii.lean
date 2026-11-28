/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
import BipolarBusemann.Internal.Section4.Thm17Incr

/-!
# Provider for `BipolarBusemann.thm_1_7_iii`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/thm_1_7_iii.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The hypothesis `hB` supplies the family `u` of vertices `x_k` and the Busemann property of `X ξ` along it; the right
boundary `eastVtx` is an admissible sequence (`ae_east_admissible`), and the edge `λ_{η_{k-1}} : x_{k-1} → x_k`
(`lemma_4_3_right`) gives the distance step (`ae_thm17_iii`).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Theorem 1.7(iii), with exactly the statement of the anchor. -/
theorem thm_1_7_iii (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind)
    (X : (ℤ → BipolarBusemann.Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp Set.univ (Set.mem_univ 0)
      (BipolarBusemann.shiftSeq ξ 0) (BipolarBusemann.xk (BipolarBusemann.shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = BipolarBusemann.XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧
        (xdp = BipolarBusemann.XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) := by
  filter_upwards [BipolarBusemann.Internal.Section4.ae_thm17_iii W xdp, hB] with ξ h hb
  exact h (fun k => X ξ k) hb

end BipolarBusemann.Internal
