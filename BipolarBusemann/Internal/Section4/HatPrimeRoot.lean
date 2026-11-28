module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeFace

/-!
# `bh_hatMap'`, part 3: the root (packet BH4)

`hatPrime_root`: for `ζ = shiftSeq ξ n`, the edge `leftOutHalf ζ (endId ζ 0 false)` is the active edge
`λ_{t - n}` where `t = β_n(1)`; in particular the root `e0` of `hatMap' ζ` is `lamId ζ ((betaV ξ n 1).getD n - n).toNat`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

theorem hatPrime_root {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n)) {t : ℤ} (ht : betaV ξ n 1 = some t) :
    n ≤ t ∧ leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) 0 false) =
      some (lamId (shiftSeq ξ n) (t - n).toNat) := by
  obtain ⟨t', ht', hnt, hb, -⟩ := beta_half_plane hO hV hA h213 hG 0
  have h1 : (Nat.succPNat 0 : ℕ+) = 1 := rfl
  rw [h1, ht] at ht'
  have := Option.some.inj ht'
  subst this
  refine ⟨hnt, ?_⟩
  rw [← bvtx_zero_eq hG.1, bedge_leftOut hG.1 0, hb]

end BipolarBusemann.Internal.Section4

end
