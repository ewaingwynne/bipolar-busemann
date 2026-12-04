module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeft
public import BipolarBusemann.Internal.Section4.RigidHdetSetRightAe
public import BipolarBusemann.Internal.Section4.SliceRegionJordan
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod

/-!
# `BallDet` set identifications, part 11: clause 2 almost surely (packet BD-S)

`ae_sideEdges_left_prime_hat`: almost surely, for every `k ≤ 0` and `n = τ_k`, the closed left side of the q-most
geodesic `ι ∘ P̂` of `M_{0,∞}` consists of the edges bordering a face of `M̂'_{n,∞}` (the left side of `β_n` in
`M_{n,∞}`, shifted) and the image under `ι = hatEdgeId ξ n` of the closed left side of `P̂` in `M(Ẑ)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Internal.LocalLimit.Exhaust

theorem ae_sideEdges_left_prime_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W, ae_oscZ W, ae_qGeod_hat W X left,
    ae_qmost_hat_tau W X left, ae_rightFaces_inter_leftFaces_empty W X left] with ξ hcmp hbg hO hgeo huniq hJ1
    k n hk hkn q hq
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨(-k).toNat, by omega⟩
  have hc := hcmp _ n hkn
  have hg := hbg _ n hkn
  have hL := hL_of_oscZ hO
  have hT : tauK (shiftSeq ξ 0) (-(j : ℤ)) = some (Tk (shiftSeq ξ 0) j) := tauK_neg hL j
  have hn : n = Tk (shiftSeq ξ 0) j := Option.some.inj (hkn.symm.trans hT)
  subst hn
  obtain ⟨q', hq'0, hq'Q, hqk⟩ := hgeo _ _ hkn
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (Tk (shiftSeq ξ 0) j : ℤ))) 0 q := by
    have h := huniq _ _ hkn (endId (Zhat (shiftSeq ξ (Tk (shiftSeq ξ 0) j : ℤ))) 0 false)
    rwa [endId_zero_false] at h
  have hqq : q = q' := hex0.unique hq hq'Q
  subst hqq
  have hJ := hJ1 _ _ hqk
  have hr : Set.range (fun i => hatEdgeId ξ (Tk (shiftSeq ξ 0) j) (q i)) =
      hatEdgeId ξ (Tk (shiftSeq ξ 0) j) '' Set.range q := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  rw [hr] at hJ
  exact sideEdges_left_prime_hat_of hc hg hq.1 (west_UL hL j)
    (fun f hR hL' => by
      have : f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (Tk (shiftSeq ξ 0) j) '' Set.range q) ∩
        LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ (Tk (shiftSeq ξ 0) j) '' Set.range q) := ⟨hR, hL'⟩
      rw [hJ] at this
      exact this)

end BipolarBusemann.Internal.Section4

end
