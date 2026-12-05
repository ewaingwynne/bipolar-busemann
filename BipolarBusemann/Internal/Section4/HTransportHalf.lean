module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SideMirrorFace
public import BipolarBusemann.Internal.Section4.Lemma412QMain
public import BipolarBusemann.Internal.Section4.Lemma412Main
public import BipolarBusemann.Internal.Section4.Lemma412Prod

/-!
# `HTransport`, part 5: the slices `H_k` of `M_{τ₁,∞}` through the quadrant map `M̂_{τ₁,∞}`

* `canonId ζ`: the canonical image in `M(ζ)` of an edge id of `M(Zhat ζ)` (`λ̂_i ↦ λ_{jdict i}`); for
  `ζ = shiftSeq ξ 0` it is `hatEdgeId ξ 0` (`hatEdgeId_zero_eq`).
* `HalfHat left X ζ`: for every `k ≥ 1`, the q-most geodesics from `y_{k-1}, y_k` of `M(ζ)` are the canonical images
  of those of `M(Zhat ζ)`, and the edge set of the slice `H_k` of `M(ζ)` is the canonical image of the edge set of
  the slice of `M(Zhat ζ)`.
* `ae_halfHat_zero`: almost surely for `ζ = shiftSeq ξ 0` (`ae_qGeodY_hat`, `slice_region_iff`,
  `sliceDSet_hat_image`); `ae_halfHat_tau`: almost surely for `ζ = shiftSeq ξ τ₁` (strong Markov,
  `map_shiftSeq_tau`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The canonical image in `M(ζ)` of an edge id of `M(Zhat ζ)`. -/
def canonId (ζ : ℕ → Step) (e : ℕ) : ℕ := lamId ζ (quadIdx ζ e)

theorem canonId_lam (ζ : ℕ → Step) (i : ℕ) : canonId ζ (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i) := by
  unfold canonId
  rw [quadIdx_lam]

theorem hatEdgeId_zero_eq (ξ : ℤ → Step) : hatEdgeId ξ 0 = canonId (shiftSeq ξ 0) := by
  funext e
  by_cases h : ∃ i, lamId (Zhat (shiftSeq ξ 0)) i = e
  · obtain ⟨i, rfl⟩ := h
    rw [canonId_lam]
    have := hatEdgeId_lam ξ 0 i
    simpa using this
  · have h' : ¬ ∃ i, lamId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i = e := by simpa using h
    unfold hatEdgeId canonId quadIdx
    rw [dif_neg h', dif_neg h]
    simp [lamId, stageN, KState.init, KState.active]

/-- The slices `H_k` of `M(ζ)` in terms of the quadrant map `M(Zhat ζ)`. -/
def HalfHat (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p q : ℕ → ℕ,
    qGeodY left X (Zhat ζ) (k - 1) = some p ∧ qGeodY left X (Zhat ζ) k = some q ∧
    (∀ t, IsActiveEdge (Zhat ζ) (p t)) ∧ (∀ t, IsActiveEdge (Zhat ζ) (q t)) ∧
    qGeodY left X ζ (k - 1) = some (fun i => canonId ζ (p i)) ∧
    qGeodY left X ζ k = some (fun i => canonId ζ (q i)) ∧
    ∀ θ : ℕ × ℕ, sliceDSet ζ (fun i => canonId ζ (p i)) (fun i => canonId ζ (q i)) θ
        (sliceRegionH ζ (fun i => canonId ζ (p i)) (fun i => canonId ζ (q i))) =
      canonId ζ '' sliceDSet (Zhat ζ) p q θ (sliceRegionH (Zhat ζ) p q)

theorem ae_halfHat_zero (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, HalfHat left X (shiftSeq ξ 0) := by
  filter_upwards [cmpCtx_zero_ae W, ae_beadGood_hat_zero W, ae_hat_hasOut_used_zero W,
    ae_qGeodY_hat W X left] with ξ hc hg hho hgeo k hk
  obtain ⟨a, p, ha, hta, -, -, hp, hP, hH⟩ := hgeo (k - 1)
  obtain ⟨a', q, ha', hta', -, -, hq, hQ, hH'⟩ := hgeo k
  have hreg := slice_region_iff hc hg (fun i => hho (usedEnd ξ 0 i true)) left X ha hta ha' hta' hp hq
  have hD := fun θ : ℕ × ℕ => sliceDSet_hat_image hc hg (q := p) (q' := q) (θ := θ) hreg
    (fun f' hf' => by
      obtain ⟨⟨x, -, hf⟩, -⟩ := hf'
      exact bdLeak_between_side hf)
  simp only [hatEdgeId_zero_eq] at hH hH' hD
  exact ⟨p, q, hP, hQ, fun t => (hp.1.2.1 t).1, fun t => (hq.1.2.1 t).1, hH, hH', hD⟩

/-- **Almost surely the slices `H_k` of `M_{τ₁,∞}` are read in the quadrant map `M̂_{τ₁,∞}`.** -/
theorem ae_halfHat_tau (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, HalfHat left X (shiftSeq ξ (tau1Z ξ)) := by
  have h := ae_lawN_of_ae_lawZ_shift0 W (ae_halfHat_zero W X left)
  have hmap : W.lawZ.map (fun ξ => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
  exact ae_of_ae_map (aemeasurable_shiftSeq_tau W) (by rw [hmap]; exact h)

end BipolarBusemann.Internal.Section4

end
