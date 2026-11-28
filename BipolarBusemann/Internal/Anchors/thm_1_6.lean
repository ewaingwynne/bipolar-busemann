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
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarBusemann.Internal.Section4.Thm16Main

/-!
# Provider for `BipolarBusemann.thm_1_6`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/thm_1_6.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Almost surely every `x_k` exists (Lemma 4.3), the right boundary `eastVtx` is an admissible sequence
(`ae_east_admissible`, S16.5), the distance differences along every admissible sequence are the constants
`XDP(x_{k'}, z) - XDP(x_k, z)` at a common cut vertex `z` (`ae_busemann_const`, S16.3, from `common_cuts`), so a Busemann
function exists and is unique (S16.4, S16.6); the measurable version is the explicit functional `busLim` of QB2 (S16.7).
-/

@[expose] public section

namespace BipolarBusemann.Internal

open MeasureTheory

/-- Theorem 1.6, with exactly the statement of the anchor. -/
theorem thm_1_6 (W : BipolarBusemann.Weights) (xdp : BipolarBusemann.XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannExistsAlong xdp Set.univ (Set.mem_univ 0)
      (BipolarBusemann.shiftSeq ξ 0) (BipolarBusemann.xk (BipolarBusemann.shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → BipolarBusemann.Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BipolarBusemann.BusemannAlong xdp Set.univ (Set.mem_univ 0)
        (BipolarBusemann.shiftSeq ξ 0) (BipolarBusemann.xk (BipolarBusemann.shiftSeq ξ 0))
        (fun k => X ξ k.1) := by
  have h := BipolarBusemann.Internal.Section4.ae_thm16 W xdp
  exact ⟨h.mono fun ξ hξ => hξ.1,
    fun ξ k => BipolarBusemann.Internal.Section4.busLim xdp (BipolarBusemann.shiftSeq ξ 0) k,
    BipolarBusemann.Internal.Section4.measurable_busLim_shift xdp 0, h.mono fun ξ hξ => hξ.2⟩

end BipolarBusemann.Internal
