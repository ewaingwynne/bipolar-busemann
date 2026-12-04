module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetRight

/-!
# `BallDet` set identifications, part 6: clause 3 almost surely (packet BD-S)

`ae_sideEdges_right_old_hat`: almost surely, for every `k ≤ 0` and `n = τ_k`, the closed right side of the q-most
geodesic `ι ∘ P̂` of `M_{0,∞}` is the union of the old block `M_{0,n}` (all edges of the stage, including the stubs)
and the image under `ι = hatEdgeId ξ n` of the closed right side of `P̂` in `M(Ẑ)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Internal.LocalLimit.Exhaust

theorem ae_sideEdges_right_old_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
          {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W, ae_oscZ W] with ξ hcmp hbg hO k n hk hkn q hq
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨(-k).toNat, by omega⟩
  have hc := hcmp _ n hkn
  have hg := hbg _ n hkn
  have hL := hL_of_oscZ hO
  have hT : tauK (shiftSeq ξ 0) (-(j : ℤ)) = some (Tk (shiftSeq ξ 0) j) := tauK_neg hL j
  have hn : n = Tk (shiftSeq ξ 0) j := Option.some.inj (hkn.symm.trans hT)
  subst hn
  exact sideEdges_right_old_hat_of hc hg hq.1 (west_UL hL j)

end BipolarBusemann.Internal.Section4

end
