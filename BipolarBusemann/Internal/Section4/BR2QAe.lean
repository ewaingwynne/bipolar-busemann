module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QFinal

/-!
# BR2 at the quiver level (packet BR2+), part 7: almost sure statements

* `br2Quiver_ae`: almost surely, for every `n : ℤ`, `M(Ẑ)` (as `UsedHP (Zhat (shiftSeq ξ n))`) embeds in
  `HatSubV (shiftSeq ξ n)`, the quiver of `M̂_{n,∞}` (`M_{n,∞}` restricted to the edges of `M̂_{n,∞}`), and the
  image is the vertex set of `M̂_{n,∞}`, the endpoints of the edges of the frozen `hatMap`
  (`IsActiveEdge ∧ SideEdgesHalf … false`).
* `br2Quiver_plane_ae`: the same in the plane quiver `PlaneSubV ξ (hatEdges ξ n)`, under the explicit link
  `hlink` between `S_1`-created edges and `hatEdges ξ n` (BH2 content).
* `hat_ctx_ae`: almost surely, for every `k` and `n = τ_k`, the hypotheses of the transfer theorems of `BR2QFinal`
  (plane containment) hold.
* `hat_dist_half0_ae`: the transferred distances, almost surely.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- Almost surely, for all `n`, the hypotheses `L`, `R` unbounded below hold for `shiftSeq ξ n`. -/
theorem ae_goodSeq_all (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ZlGoodSeq (shiftSeq ξ n) :=
  ae_all_shift W (zl_ae_goodSeq W)

/-- **BR2 at the quiver level.**  Almost surely, for every `n : ℤ`, the quiver of the walk `Ẑ` of `M_{n,∞}`
embeds in the quiver `HatSubV (shiftSeq ξ n)` of `M̂_{n,∞}`, with image the vertex set of `M̂_{n,∞}`. -/
theorem br2Quiver_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    ∃ e : QEmb (UsedHP (Zhat (shiftSeq ξ n))) (HatSubV (shiftSeq ξ n)),
      Set.range (fun v => (e.f v : HalfPlane (shiftSeq ξ n))) =
        {v | ∃ (k : ℕ) (σ : Bool), endId (shiftSeq ξ n) k σ = v ∧
          lamId (shiftSeq ξ n) k ∈ {e | IsActiveEdge (shiftSeq ξ n) e ∧
            e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false}} := by
  filter_upwards [ae_goodSeq_all W] with ξ hG n
  obtain ⟨hL, hR⟩ := hG n
  refine ⟨hatQEmb hL hR, ?_⟩
  have hE := hatEdges_eq_S1c hL hR
  ext v
  show v ∈ Set.range (hatVtxQ (shiftSeq ξ n)) ↔ _
  rw [hatVtxQ_range hL hR]
  have hE' : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈ {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} ↔
      S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) := fun k => by
    rw [hE]; rfl
  constructor
  · rintro ⟨k, σ, h1, h2⟩
    exact ⟨k, σ, h1, (hE' k).2 h2⟩
  · rintro ⟨k, σ, h1, h2⟩
    exact ⟨k, σ, h1, (hE' k).1 h2⟩

/-- **BR2 at the quiver level, in the plane.**  Almost surely, for every `n : ℤ`, if the `S_1`-created edges of
`M_{n,∞}` are the edges `λ_{n+k}` with `n + k ∈ hatEdges ξ n`, then `M(Ẑ)` embeds in `PlaneSubV ξ (hatEdges ξ n)`
with image the plane vertices of the edges of `M̂_{n,∞}`. -/
theorem br2Quiver_plane_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    (∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n) →
    ∃ e : QEmb (UsedHP (Zhat (shiftSeq ξ n))) (PlaneSubV ξ (hatEdges ξ n)),
      Set.range e.f = {w : Vtx ξ | ∃ (k : ℕ) (σ : Bool), n + (k : ℤ) ∈ hatEdges ξ n ∧
        (Quot.mk (Glue ξ) (n + (k : ℤ), σ) : Vtx ξ) = w} := by
  filter_upwards [ae_goodSeq_all W] with ξ hG n hlink
  obtain ⟨hL, hR⟩ := hG n
  exact ⟨hatPlaneQEmb hL hR hlink, hatPlane_range hL hR hlink⟩

theorem plane_hmin {ξ : ℤ → Step} {n : ℕ}
    (hmin : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false) :
    ∀ s : ℤ, 0 ≤ s → s < (n : ℤ) →
      (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) ((n : ℤ), false) := by
  intro s hs0 hsn heq
  obtain ⟨s', rfl⟩ : ∃ s' : ℕ, s = (s' : ℤ) := ⟨s.toNat, by omega⟩
  have h1 : (Quot.mk (Glue ξ) (0 + (s' : ℤ), false) : Vtx ξ) = Quot.mk (Glue ξ) (0 + (n : ℤ), false) := by
    simpa using heq
  exact hmin s' (by exact_mod_cast hsn) ((quot_eq_iff_endId ξ 0 s' n false false).1 h1)

/-- **The plane containment hypotheses at `τ_k`.**  Almost surely, for every `k` and `n = τ_k`:
`OscZ`, `VertexExh`, `PAcyclic`, `Sub213 ξ n`, no edge `λ_s` with `0 ≤ s < n` starts at `λ_n^-`, and `L`, `R` are
unbounded below for `shiftSeq ξ n`. -/
theorem hat_ctx_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n →
      OscZ ξ ∧ VertexExh ξ ∧ PAcyclic ξ ∧ Sub213 ξ (n : ℤ) ∧
      (∀ s : ℤ, 0 ≤ s → s < (n : ℤ) →
        (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) ((n : ℤ), false)) ∧
      ZlGoodSeq (shiftSeq ξ (n : ℤ)) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W] with ξ hO hV hP h213 hG k n hn
  obtain ⟨v', -, hnv, hmin⟩ := tauK_spec hn
  have hmin' : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false := by
    intro s hs
    rw [hnv]
    exact hmin s hs
  exact ⟨hO, hV, pAcyclic_of_paths ξ hP.2.2, h213 n, plane_hmin hmin', hG n⟩

/-- The root `λ_0^-` of `M(Ẑ)` is the vertex `λ_n^-` of `M̂_{n,∞}`, reachable from itself. -/
theorem hatPlaneVtx_root_mem {ξ : ℤ → Step} {n : ℕ}
    (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ (n : ℤ)) n' ≤ c)
    (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ (n : ℤ)) n' ≤ c) :
    (hatPlaneVtx ξ (n : ℤ) ⟨endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false, 0, false, rfl⟩ :
      PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ) := by
  rw [hatPlaneVtx_eq hL hR (u := ⟨endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false, 0, false, rfl⟩)
    (i := 0) (σ := false) rfl,
    jdict_zero]
  have hz : (n : ℤ) + ((0 : ℕ) : ℤ) = n := by simp
  rw [hz]
  exact ReflTransGen.refl

/-- **Transferred distances, almost surely.**  Almost surely, for every `k` with `τ_k = n`, under the link between
`S_1`-created edges and `hatEdges ξ n`, distances in `M̂_{n,∞}` between vertices (the first reachable from
`λ_n^-`) equal the distances in `M_{0,∞}`. -/
theorem hat_dist_half0_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n →
    (∀ j : ℕ, S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j) ↔
      (n : ℤ) + (j : ℤ) ∈ hatEdges ξ (n : ℤ)) →
    ∀ (X : XDPKind) (a b : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))),
      (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ) →
      XDPKind.dist (V := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) X a b =
        XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n a).1 (hatToHalf0 ξ n b).1 := by
  filter_upwards [hat_ctx_ae W] with ξ h k n hn hlink X a b ha
  obtain ⟨hO, hV, hA, h213, hmin, hL, hR⟩ := h k n hn
  exact hat_dist_half0 hL hR hlink hO hV hA h213 hmin X a b ha

end BipolarBusemann.Internal.Section4

end
