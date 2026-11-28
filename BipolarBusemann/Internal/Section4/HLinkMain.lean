module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HLinkReach
public import BipolarBusemann.Internal.Section4.PlaneRotAe

/-!
# `hlink` and `bh_hatMap` (packet HL)

* `ae_qbGood_hat`: almost surely, for every `n`, the walk `Ẑ` of `M_{n,∞}` is a good quadrant walk (`QbGood`).
* `hlink_ae`: **the side-edge dictionary**.  Almost surely, for all `n` and `k`, the edge `λ_k` of `M_{n,∞}` is
  `S_1`-created iff `n + k ∈ hatEdges ξ n`.  `→`: the tail is reachable from the source of `M(Ẑ)`, hence from
  `λ_n^-` in the plane (`lemma42_edges`).  `←`: `lemma42_first` gives a path of edges of `M̂_{n,∞}` from `λ_n^-`;
  the `S_1`-vertices are out-closed (`HLinkVtx`).
* `bh_hatMap`: almost surely, for all `n`, `hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Relation Quiver BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball MeasureTheory

/-- Almost surely, for every `n`, the quadrant walk `Ẑ` of `M_{n,∞}` is a good quadrant walk. -/
theorem ae_qbGood_hat (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, QbGood (Zhat (shiftSeq ξ n)) := by
  have hq := zl_br1_isQuadrantLaw W
  have hμ : IsQuadrantLaw W 0 (W.lawN.map ZlZhatT) := by rw [map_ZhatT_eq W hq]; exact hq
  have h1 := ae_qbGood W hμ
  have h2 := ae_of_ae_map (zl_measurable_ZhatT W).aemeasurable h1
  have h3 : ∀ᵐ ζ ∂W.lawN, QbGood (Zhat ζ) := by
    filter_upwards [h2, zl_ae_goodSeq W] with ζ hζ hG
    simpa [ZlZhatT, hG] using hζ
  exact ae_all_shift W h3

/-- **The side-edge dictionary `hlink`.** -/
theorem hlink_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (k : ℕ),
    S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W, ae_qbGood_hat W] with ξ hO hV hP h213 hG hQ n k
  have hA := pAcyclic_of_paths ξ hP.2.2
  obtain ⟨hL, hR⟩ := hG n
  constructor
  · intro hs
    exact (lemma42_edges hO hV hA n (h213 n)).2 ⟨by omega, hl_reach_of_s1c hL hR (hQ n) k hs⟩
  · intro ht
    have hv : hatVtx ξ n (Quot.mk (Glue ξ) (n + (k : ℤ), false)) := ⟨_, ht, Or.inl rfl⟩
    have hr := lemma42_first hO hV hA n (h213 n) hv
    obtain ⟨k', σ, hk, hs⟩ := hl_hat_reach_s1v hL hR hr
    have he : endId (shiftSeq ξ n) k false = endId (shiftSeq ξ n) k' σ :=
      (quot_eq_iff_endId ξ n _ _ _ _).1 hk.symm
    exact s1c_of_tail hL hR k (by rw [he]; exact hs)

/-- **`bh_hatMap`.** -/
theorem bh_hatMap (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    ∀ n : ℤ, hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n := by
  filter_upwards [bh_hatMap_of_link W, hlink_ae W] with ξ h1 h2 using h1 h2


end BipolarBusemann.Internal.Section4

end
