module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedPlanar
public import BipolarBusemann.Internal.Section4.Lemma45SeedBdy
public import BipolarBusemann.Internal.Section4.Lemma45BallHat
public import BipolarBusemann.Internal.Section4.BdLeakAe

/-!
# Lemma 4.5, the right side at `τ_k`, `k ≥ 0`, is the quadrant side (packet B9A-REST, (S) and (B))

* `ae_sideEdges_right_hat` ((S), for `k ≥ 0`): almost surely, for `n = τ_k`, `k ≥ 0`, the closed right side of
  `ι ∘ P̂` in `M_{0,∞}` is the image of the closed right side of `P̂` in `M(Ẑ)`.  ((S) fails for `k < 0`: there
  the right side of `P^q_{x_k}` contains `M_{0,τ_k}`, see Figure 8.)
* `ae_qSide_right_eq_hat`: the statement of `review/plans/chain47-interface.md` §5, unconditionally.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

theorem ae_sideEdges_right_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k n : ℕ), tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W] with ξ hcmp hbg k n hn q hq
  have hc := hcmp (k : ℤ) n hn
  have hg := hbg (k : ℤ) n hn
  have hn' : n = eta (shiftSeq ξ 0) k :=
    Option.some.inj (hn.symm.trans (tauK_pos (hR_of_oscZ hc.hO) k))
  exact sideEdges_right_hat_of hc hg hq.1
    (fun e he F h => faceSide_right_half0_to_hat hc hn' he h)
    (fun e he f hf hs => rightFace_not_left_boundary hg X hq.1 he hf hs)

/-- **The right side of `P^q_{x_k}` in `M_{0,∞}`, `k ≥ 0`, is the right side of the q-most geodesic of the
quadrant `M̂_{τ_k,∞}`** (interface §5). -/
theorem ae_qSide_right_eq_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k n : ℕ), tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left X false (shiftSeq ξ 0) (k : ℤ) =
        qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0 := by
  filter_upwards [ae_qGeod_hat W X left, ae_sideEdges_right_hat W X left, ae_ball_hat W X left]
    with ξ hg hS' hB' k n hn
  obtain ⟨q, hq0, hqq, hqk⟩ := hg (k : ℤ) n hn
  unfold qSideMap
  rw [hqk, hq0]
  simp only [Option.bind_some]
  have hr : Set.range (fun i => hatEdgeId ξ n (q i)) = hatEdgeId ξ n '' Set.range q := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  rw [hr, hS' k n hn q hqq]
  exact hB' (k : ℤ) n hn q hqq false

end BipolarBusemann.Internal.Section4

end
