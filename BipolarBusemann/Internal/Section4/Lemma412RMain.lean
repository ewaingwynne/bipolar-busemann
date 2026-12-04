module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412RRegion
public import BipolarBusemann.Internal.Section4.Lemma412RGeod
public import BipolarBusemann.Internal.Section4.Lemma412TMain
public import BipolarBusemann.Internal.Section4.SliceRegionJordan
public import BipolarBusemann.Internal.Section4.SliceNCMain
public import BipolarBusemann.Internal.Section4.SliceOuterLate

/-!
# `HGReindex` (packet T6bF-2), part R7: assembly

* `gSlice_hat_eq`: deterministic comparison of the `G`-slice of `M_{0,∞}` between `ι ∘ P̂`, `ι ∘ Q̂` with the
  `G`-slice of the quadrant `M(ẑ)` between `P̂`, `Q̂`;
* `hGReindex_of_base`: **conditional helper** (distinct name): `HGReindex W xdp left` from the planar fact `GBaseHat`
  of the quadrant slices, almost surely.  All the other ingredients are proved: the east dictionary
  (`hat_east_dict`), the geodesics (`ae_qGeod_hat_east`), the regions (`gRegion_forward`, `gRegion_back`) and the
  classes (`sliceMap_hat_eq_n`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant Filter

variable {ξ : ℤ → Step} {n : ℕ}

/-- **The `G`-slice of `M_{0,∞}` between `ι ∘ P̂` and `ι ∘ Q̂` is the `G`-slice of the quadrant.** -/
theorem gSlice_hat_eq (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {x y : ℕ}
    {P Q : ℕ → ℕ} (hPg : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x P)
    (hQg : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) y Q)
    (hJ : RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
      LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) = ∅)
    (hRP : ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P),
      ∃ f' e0 s0, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e0 s0 = some f' ∧ f = hatEdgeId ξ n f')
    (hBase : ∀ θ, coalescence? P Q = some θ → GBaseHat (Zhat (shiftSeq ξ (n : ℤ))) P Q θ) :
    (coalescence? (fun i => hatEdgeId ξ n (P i)) (fun i => hatEdgeId ξ n (Q i))).bind (fun θ =>
      sliceMap (shiftSeq ξ 0) (fun i => hatEdgeId ξ n (P i)) (fun i => hatEdgeId ξ n (Q i)) θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ n (P i)) ∩
          LeftFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ n (Q i)))
        (2 * hatEdgeId ξ n (P 0))) =
    (coalescence? P Q).bind (fun θ =>
      sliceMap (Zhat (shiftSeq ξ (n : ℤ))) P Q θ
        (RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) ∩
          LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q)) (2 * P 0)) := by
  have hPa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (P t) := fun t => (hPg.2.1 t).1
  have hQa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (Q t) := fun t => (hQg.2.1 t).1
  have hco : coalescence? (fun i => hatEdgeId ξ n (P i)) (fun i => hatEdgeId ξ n (Q i)) =
      coalescence? P Q := by
    refine coalescence_congr (fun a b => ⟨fun h t => ?_, fun h t => ?_⟩)
    · exact hatEdgeId_inj ξ n hc (hPa _) (hQa _) (h t)
    · exact congrArg _ (h t)
  rw [hco]
  cases hθ : coalescence? P Q with
  | none => rfl
  | some θ =>
    simp only [Option.bind_some]
    have hθ' : ∀ t, P (t + θ.1) = Q (t + θ.2) := (coalescence_spec hθ).1
    rw [range_hat_comp, range_hat_comp]
    refine sliceMap_hat_eq_n (b := 0) hc hg (by norm_num) hPa hQa (fun f => ⟨fun hf => ?_, fun ⟨f', hf', hff⟩ => ?_⟩)
      (fun f' hf' => rightFaces_side hf'.1)
    · exact gRegion_back hc hg hPa hQa hθ' hJ hRP (hBase θ hθ) hf
    · rw [hff]; exact gRegion_forward hc hg hPg hQg hf'

/-- **`HGReindex`, conditional on the planar fact `GBaseHat` of the quadrant slices.**  Conditional helper
(distinct name).  The hypothesis `hBase` says: for the `q`-most geodesics `P̂`, `Q̂` of the quadrant `M̂_{τ_1,∞}`
from `x̂_j`, `x̂_{j+1}` which coalesce at `θ`, the right face of every edge of `P̂[0, θ^-)` is a left face of `Q̂`.
It is the quadrant analogue of `ae_slice_seg_faces`, true in `M_{0,∞}`. -/
theorem hGReindex_of_base (W : Weights) (xdp : XDPKind) (left : Bool)
    (hBase : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) 1 = some n → ∀ (j : ℕ) (P Q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left xdp (Zhat (shiftSeq ξ (n : ℤ))) (j : ℤ) = some P →
      qGeod left xdp (Zhat (shiftSeq ξ (n : ℤ))) ((j : ℤ) + 1) = some Q →
      coalescence? P Q = some θ → GBaseHat (Zhat (shiftSeq ξ (n : ℤ))) P Q θ) :
    HGReindex W xdp left := by
  filter_upwards [ae_qGeod_hat_east W xdp left, cmpCtx_ae W, ae_beadGood_hat_tau W, ae_tauK_isSome W,
    ae_rightFaces_inter_leftFaces_empty W xdp left, ae_rightFaces_mono W xdp left, hBase] with ξ hgeo hcmp hbg
    htau hJ1 hmono hb k
  obtain ⟨n, hn⟩ := htau 1
  have htau1 : tau1Z ξ = (n : ℤ) := by simp [tau1Z, hn]
  rw [htau1]
  have hc := hcmp 1 n hn
  have hg := hbg 1 n hn
  have hn' : n = eta (shiftSeq ξ 0) 1 :=
    Option.some.inj (hn.symm.trans (tauK_pos (hR_of_oscZ hc.hO) 1))
  obtain ⟨j, hk⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  obtain ⟨a, P, -, -, -, -, hPq, hPz, hP0⟩ := hgeo n hn j
  obtain ⟨a', Q, -, -, -, -, hQq, hQz, hQ0⟩ := hgeo n hn (j + 1)
  obtain ⟨a₀, q₀, -, -, hxa₀, -, hq₀, -, hq₀0⟩ := hgeo n hn 0
  have e1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
  rw [e1] at hQz hQ0
  have ha00 : @Eq ℕ a₀.1 0 := by
    have := xk_zero (Zhat (shiftSeq ξ (n : ℤ)))
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, this] at hxa₀
    rw [← Option.some.inj hxa₀]; exact endId_zero_false _
  have hq₀' : IsInfGeodesic xdp (Zhat (shiftSeq ξ (n : ℤ))) 0 q₀ := ha00 ▸ hq₀.1
  rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num] at hq₀0
  have hJ := hJ1 ((j : ℤ) + 1 + 1) _ hQ0
  rw [range_hat_comp] at hJ
  have hRP : ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P),
      ∃ f' e0 s0, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e0 s0 = some f' ∧ f = hatEdgeId ξ n f' := by
    intro f hf
    have hsub := (hmono 1 ((j : ℤ) + 1) _ _ hq₀0 hP0 (by omega)).1
    rw [range_hat_comp, range_hat_comp] at hsub
    obtain ⟨f', hf', rfl⟩ := rightFaces_back hc hg hq₀' hn' f (hsub hf)
    obtain ⟨e0, s0, h0⟩ := rightFaces_side hf'
    exact ⟨f', e0, s0, h0, rfl⟩
  have hfin := gSlice_hat_eq hc hg hPq.1 hQq.1 hJ hRP (fun θ hθ => hb n hn j P Q θ hPz hQz hθ)
  rw [hk]
  push_cast
  unfold sliceG
  rw [show (j : ℤ) + 1 - 1 = j by ring, show (j : ℤ) + 1 + 1 - 1 = (j : ℤ) + 1 by ring, hPz, hQz, hP0, hQ0]
  simp only [Option.bind_some]
  exact hfin.symm

/-- **`HGReindex`, conditional on the partition of the faces of the quadrant by `Q̂`.**  Conditional helper
(distinct name).  The hypothesis `hU` is the dual connectivity of the quadrant minus a q-most geodesic from `x̂_{j+1}`:
every face of `M(ẑ)` is a left or a right face of `Q̂`.  Everything else (the planar input in `M_{0,∞}`, `J1`,
`ae_slice_seg_faces`, edge-disjointness of the segments) is proved. -/
theorem hGReindex_of_partition (W : Weights) (xdp : XDPKind) (left : Bool)
    (hU : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) 1 = some n → ∀ (j : ℕ) (Q : ℕ → ℕ),
      qGeod left xdp (Zhat (shiftSeq ξ (n : ℤ))) ((j : ℤ) + 1) = some Q →
      ∀ (f' e : ℕ) (s : Bool), faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some f' →
        f' ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q) ∨
          f' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q)) :
    HGReindex W xdp left := by
  refine hGReindex_of_base W xdp left ?_
  filter_upwards [hU, ae_qGeod_hat_east W xdp left, cmpCtx_ae W, ae_beadGood_hat_tau W,
    ae_slice_seg_faces W xdp left, ae_segments_edge_disjoint W xdp left,
    ae_rightFaces_inter_leftFaces_empty W xdp left] with ξ hU' hgeo hcmp hbg hseg hdis hJ1 n hn j P Q θ hP hQ hθ
  have hc := hcmp 1 n hn
  have hg := hbg 1 n hn
  obtain ⟨a, P', -, -, -, -, hPq, hPz, hP0⟩ := hgeo n hn j
  obtain ⟨a', Q', -, -, -, -, hQq, hQz, hQ0⟩ := hgeo n hn (j + 1)
  have e1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
  rw [e1] at hQz hQ0
  obtain rfl : P' = P := Option.some.inj (hPz.symm.trans hP)
  obtain rfl : Q' = Q := Option.some.inj (hQz.symm.trans hQ)
  have hPa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (P' t) := fun t => (hPq.1.2.1 t).1
  have hQa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (Q' t) := fun t => (hQq.1.2.1 t).1
  have hco : coalescence? (fun i => hatEdgeId ξ n (P' i)) (fun i => hatEdgeId ξ n (Q' i)) =
      coalescence? P' Q' := by
    refine coalescence_congr (fun a b => ⟨fun h t => ?_, fun h t => ?_⟩)
    · exact hatEdgeId_inj ξ n hc (hPa _) (hQa _) (h t)
    · exact congrArg _ (h t)
  have hp0 : qGeod left xdp (shiftSeq ξ 0) ((j : ℤ) + 1 + 1 - 1) = some (fun i => hatEdgeId ξ n (P' i)) := by
    rw [show (j : ℤ) + 1 + 1 - 1 = (j : ℤ) + 1 by ring]; exact hP0
  have hJ := hJ1 ((j : ℤ) + 1 + 1) _ hQ0
  rw [range_hat_comp] at hJ
  obtain ⟨-, hseg2⟩ := hseg ((j : ℤ) + 1 + 1) _ _ θ hp0 hQ0 (by rw [hco]; exact hθ)
  obtain ⟨hd1, -⟩ := hdis ((j : ℤ) + 1 + 1) _ _ θ hp0 hQ0 (by rw [hco]; exact hθ)
  refine gBaseHat_of_partition hc hg hPa hQq.1 hJ (fun s hs f hf => ?_) (hU' n hn j Q' hQ)
  obtain ⟨σ, f₀, hf₀, hf₀L⟩ := hseg2 s hs
  rw [range_hat_comp] at hf₀L
  cases σ
  · have hnot : hatEdgeId ξ n (P' s) ∉ hatEdgeId ξ n '' Set.range Q' := by
      rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact hd1 s t hs ht.symm
    exact leftFaces_cross hnot false hf₀ (by simpa using hf) hf₀L
  · have hff : f₀ = f := Option.some.inj (hf₀.symm.trans hf)
    rw [← hff]; exact hf₀L

end BipolarBusemann.Internal.Section4

end
