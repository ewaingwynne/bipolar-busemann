module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QAe
public import BipolarBusemann.Internal.Section4.ContainPath
public import BipolarBusemann.Internal.Section4.HLinkMain

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 1: the dictionary of ids

Setting: `ξ : ℤ → Step`, `n : ℕ`, `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'` (the quadrant walk of `M̂_{n,∞}`),
`ζ₀ = shiftSeq ξ 0` (the walk of `M_{0,∞}`).  All carriers are named explicitly (ERRATA R6).

* `CmpCtx ξ n`: the deterministic hypotheses under which the BR2+/B6a transfer theorems hold; `cmpCtx_ae`
  (for `n = τ_k`) and `cmpCtx_zero_ae` (for `n = 0`) are its non-vacuity statements.
* `hatEdgeId ξ n`: the edge-id dictionary `λ̂_i ↦ λ_{n + jdict ζ' i}` from the edge ids of `M(ẑ)` to those of
  `M_{0,∞}`.
* `hatToHalf0_endId`: the vertex dictionary `hatToHalf0` on endpoints of edges.
* `HatReach`: a vertex of `M(ẑ)` reachable from the root, and its closure under edges.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The deterministic context of the comparison of `M_{0,∞}` with `M̂_{n,∞}`. -/
structure CmpCtx (ξ : ℤ → Step) (n : ℕ) : Prop where
  hO : OscZ ξ
  hV : VertexExh ξ
  hA : PAcyclic ξ
  h213 : Sub213 ξ (n : ℤ)
  hmin : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false
  hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ (n : ℤ)) n' ≤ c
  hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ (n : ℤ)) n' ≤ c
  hlink : ∀ k : ℕ, S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) k) ↔
    (n : ℤ) + (k : ℤ) ∈ hatEdges ξ (n : ℤ)

/-- Non-vacuity of `CmpCtx` at the times `τ_k`: almost surely, for every `k` and `n` with `τ_k = n`. -/
theorem cmpCtx_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n → CmpCtx ξ n := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W, hlink_ae W] with ξ hO hV hP h213 hG hlk k n hn
  have hA := pAcyclic_of_paths ξ hP.2.2
  obtain ⟨v', -, hnv, hmin⟩ := tauK_spec hn
  have hmin' : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false := by
    intro s hs
    rw [hnv]
    exact hmin s hs
  exact ⟨hO, hV, hA, h213 n, hmin', (hG n).1, (hG n).2, hlk n⟩

/-- Non-vacuity of `CmpCtx` at `n = 0`: almost surely. -/
theorem cmpCtx_zero_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, CmpCtx ξ 0 := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W, hlink_ae W] with ξ hO hV hP h213 hG hlk
  have hA := pAcyclic_of_paths ξ hP.2.2
  exact ⟨hO, hV, hA, h213 0, fun s hs => absurd hs (Nat.not_lt_zero _), (hG 0).1, (hG 0).2, hlk 0⟩

section

variable {ξ : ℤ → Step} {n : ℕ}

/-- The edge-id dictionary from `M(ẑ)` to `M_{0,∞}`: `λ̂_i ↦ λ_{n + jdict ζ' i}`; junk (`0`) off the active
edges of `M(ẑ)`. -/
def hatEdgeId (ξ : ℤ → Step) (n : ℕ) (e : ℕ) : ℕ :=
  open Classical in
  if h : ∃ i, lamId (Zhat (shiftSeq ξ (n : ℤ))) i = e then
    lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) h.choose)
  else 0

theorem hatEdgeId_lam (ξ : ℤ → Step) (n i : ℕ) :
    hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) =
      lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) := by
  have h : ∃ i', lamId (Zhat (shiftSeq ξ (n : ℤ))) i' = lamId (Zhat (shiftSeq ξ (n : ℤ))) i := ⟨i, rfl⟩
  have hc := KState.lamId_inj _ h.choose_spec
  unfold hatEdgeId
  simp only [h, ↓reduceDIte, hc]

theorem hatEdgeId_inj (ξ : ℤ → Step) (n : ℕ) (hc : CmpCtx ξ n) {e e' : ℕ}
    (he : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) (he' : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e')
    (h : hatEdgeId ξ n e = hatEdgeId ξ n e') : e = e' := by
  obtain ⟨i, rfl⟩ := he
  obtain ⟨i', rfl⟩ := he'
  rw [hatEdgeId_lam, hatEdgeId_lam] at h
  have := KState.lamId_inj _ h
  have h2 := canon_jdict_inj hc.hL hc.hR (by omega : jdict (shiftSeq ξ (n : ℤ)) i =
    jdict (shiftSeq ξ (n : ℤ)) i')
  rw [h2]

/-- The vertex dictionary on endpoints of edges: `endId ẑ i σ ↦ endId ζ₀ (n + jdict ζ' i) σ`. -/
theorem endId0_iff (ξ : ℤ → Step) (n j j' : ℕ) (σ σ' : Bool) :
    endId (shiftSeq ξ 0) (n + j) σ = endId (shiftSeq ξ 0) (n + j') σ' ↔
      endId (shiftSeq ξ (n : ℤ)) j σ = endId (shiftSeq ξ (n : ℤ)) j' σ' := by
  rw [endId_eq_iff_glue ξ 0, endId_eq_iff_glue ξ (n : ℤ)]
  push_cast
  simp only [zero_add]

variable (hc : CmpCtx ξ n)

include hc in
theorem hatToHalf0_endId (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (i : ℕ) (σ : Bool)
    (h : endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = a.1) :
    (hatToHalf0 ξ n a).1 = endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ := by
  have h1 := hatToHalf0_plane hc.hL hc.hR a
  rw [hatPlaneVtx_eq hc.hL hc.hR h] at h1
  have h2 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n a) =
      (halfToPlaneAt ξ 0).f (hatToHalf0 ξ n a).1 := rfl
  rw [h2] at h1
  have h3 : (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ) =
      (Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) : Vtx ξ) := by
    have := (halfToPlaneAt ξ 0).f_endId (n + jdict (shiftSeq ξ (n : ℤ)) i) σ
    rw [this]
    push_cast
    simp only [zero_add]
    rfl
  exact (halfToPlaneAt ξ 0).injOn (hatToHalf0 ξ n a).2 ⟨_, σ, rfl⟩ (h1.trans h3.symm)

end

end BipolarBusemann.Internal.Section4

end
