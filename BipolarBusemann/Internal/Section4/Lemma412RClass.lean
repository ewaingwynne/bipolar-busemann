module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412RShift
public import BipolarBusemann.Internal.Section4.Lemma412QSlice

/-!
# `HGReindex` (packet T6bF-2), part R5: slice classes of `M_{0,∞}` and of the quadrant `M̂_{n,∞}`, general `n`

The `n`-general form of `sliceMap_hat_eq`, through the shift `ofRel_ksubDM_shift` of `M_{n,∞}` into `M_{0,∞}` and the
cut-time comparison `ofRel_ksubDM_hat_canon` of `M_{n,∞}` with `M(Ẑ)`:

* `shiftSet_canon_eq`: the shifted canonical image of a set `D̂` of edges of `M(ẑ)` is `ι '' D̂`;
* `ofRel_ksubDM_hat_half0`: the class of the finite restrictions of `M_{0,∞}` to `ι '' D̂` equals the class of those
  of `M(ẑ)` to `D̂`;
* `sliceDSet_hat_image_n`, `sliceDSet_hat_active_n`: the edge sets of the slices;
* `sliceMap_hat_eq_n`: the class of the slice of `M_{0,∞}` is that of the quadrant slice.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

theorem shiftSet_canon_eq (Dh : Set ℕ) (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) :
    shiftSet ξ n (canonEdges (shiftSeq ξ (n : ℤ)) Dh) = hatEdgeId ξ n '' Dh := by
  ext e
  constructor
  · rintro ⟨j, ⟨i, hi, hij⟩, rfl⟩
    have := lamId_inj _ hij
    subst this
    exact ⟨_, hi, hatEdgeId_lam ξ n i⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, rfl⟩ := hact f hf
    exact ⟨jdict (shiftSeq ξ (n : ℤ)) i, ⟨i, hf, rfl⟩, (hatEdgeId_lam ξ n i).symm⟩

/-- **The class of the finite restrictions of `M_{0,∞}` to `ι '' D̂` is that of `M(ẑ)` to `D̂`.** -/
theorem ofRel_ksubDM_hat_half0 (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (Dh : Set ℕ)
    (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {i0 b : ℕ}
    (he0 : lamId (Zhat (shiftSeq ξ (n : ℤ))) i0 ∈ Dh) (hb : b < 2) :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ 0) k) (hatEdgeId ξ n '' Dh) ∅
        (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) + b) M)) =
    MapWM.ofRel (fun _ M => ∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat (shiftSeq ξ (n : ℤ))) m) Dh ∅
        (2 * lamId (Zhat (shiftSeq ξ (n : ℤ))) i0 + b) M)) := by
  have h1 := ofRel_ksubDM_hat_canon hc.hL hc.hR hg Dh hact he0 hb
  have hcanon : ∀ e ∈ canonEdges (shiftSeq ξ (n : ℤ)) Dh, IsActiveEdge (shiftSeq ξ (n : ℤ)) e := by
    rintro e ⟨i, -, rfl⟩; exact ⟨_, rfl⟩
  have h2 := ofRel_ksubDM_shift (ξ := ξ) (n := n) hcanon (i0 := jdict (shiftSeq ξ (n : ℤ)) i0) (b := b)
    ⟨i0, he0, rfl⟩ hb
  rw [shiftSet_canon_eq Dh hact] at h2
  rw [hatEdgeId_lam]
  exact h2.symm.trans h1

/-- The edge sets of the slices correspond. -/
theorem sliceDSet_hat_image_n (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ))))
    {q q' : ℕ → ℕ} {θ : ℕ × ℕ} {R Rh : Set ℕ}
    (hR : ∀ f, f ∈ R ↔ ∃ f' ∈ Rh, f = hatEdgeId ξ n f')
    (hRs : ∀ f' ∈ Rh, ∃ e s, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some f') :
    sliceDSet (shiftSeq ξ 0) (fun t => hatEdgeId ξ n (q t)) (fun t => hatEdgeId ξ n (q' t)) θ R =
      hatEdgeId ξ n '' sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh := by
  ext e
  constructor
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨f, hf, hs⟩)
    · exact ⟨q t, Or.inl (Or.inl ⟨t, ht, rfl⟩), rfl⟩
    · exact ⟨q' t, Or.inl (Or.inr ⟨t, ht, rfl⟩), rfl⟩
    · obtain ⟨f', hf', rfl⟩ := (hR f).1 hf
      obtain ⟨e0, s0, h0⟩ := hRs f' hf'
      rcases hs with hs | hs
      · obtain ⟨e₁, -, rfl, hs₁⟩ := bdLeak_face_image hc hg h0 hs
        exact ⟨e₁, Or.inr ⟨f', hf', Or.inl hs₁⟩, rfl⟩
      · obtain ⟨e₁, -, rfl, hs₁⟩ := bdLeak_face_image hc hg h0 hs
        exact ⟨e₁, Or.inr ⟨f', hf', Or.inr hs₁⟩, rfl⟩
  · rintro ⟨e₁, ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨f', hf', hs⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    · refine Or.inr ⟨hatEdgeId ξ n f', (hR _).2 ⟨f', hf', rfl⟩, ?_⟩
      rcases hs with hs | hs
      · obtain ⟨i, rfl⟩ := bdLeak_quad_active hg hs
        exact Or.inl (faceSide_hat_to_half0 hc hs)
      · obtain ⟨i, rfl⟩ := bdLeak_quad_active hg hs
        exact Or.inr (faceSide_hat_to_half0 hc hs)

/-- The edge sets of the quadrant slice are active. -/
theorem sliceDSet_hat_active_n (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {q q' : ℕ → ℕ} {θ : ℕ × ℕ}
    {Rh : Set ℕ} (hq : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (q t))
    (hq' : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (q' t)) :
    ∀ e ∈ sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh,
      IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e := by
  rintro e ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨f, -, hs | hs⟩)
  · exact hq t
  · exact hq' t
  · exact bdLeak_quad_active hg hs
  · exact bdLeak_quad_active hg hs

/-- **The class of the slice of `M_{0,∞}` equals the class of the slice of the quadrant `M̂_{n,∞}`** (the
`n`-general form of `sliceMap_hat_eq`, rooted at the dart `2 p 0 + b`). -/
theorem sliceMap_hat_eq_n (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ))))
    {q q' : ℕ → ℕ} {θ : ℕ × ℕ} {R Rh : Set ℕ} {b : ℕ} (hb : b < 2)
    (hq : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (q t))
    (hq' : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (q' t))
    (hR : ∀ f, f ∈ R ↔ ∃ f' ∈ Rh, f = hatEdgeId ξ n f')
    (hRs : ∀ f' ∈ Rh, ∃ e s, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some f') :
    sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ n (q t)) (fun t => hatEdgeId ξ n (q' t)) θ R
      (2 * hatEdgeId ξ n (q 0) + b) =
    sliceMap (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh (2 * q 0 + b) := by
  have hD := sliceDSet_hat_image_n hc hg (q := q) (q' := q') (θ := θ) hR hRs
  have hact := sliceDSet_hat_active_n hg (θ := θ) (Rh := Rh) hq hq'
  obtain ⟨i0, hi0⟩ := hq 0
  by_cases he0 : q 0 ∈ sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh
  · have h1 : sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ n (q t)) (fun t => hatEdgeId ξ n (q' t)) θ R
        (2 * hatEdgeId ξ n (q 0) + b) =
        MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ 0) k)
          (hatEdgeId ξ n '' sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh) ∅
            (2 * hatEdgeId ξ n (q 0) + b) M)) := by
      rw [← hD]
      rfl
    have h2 : sliceMap (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh (2 * q 0 + b) =
        MapWM.ofRel (fun _ M => ∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat (shiftSeq ξ (n : ℤ))) m)
          (sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh) ∅ (2 * q 0 + b) M)) := rfl
    rw [h1, h2]
    rw [← hi0] at he0 ⊢
    exact ofRel_ksubDM_hat_half0 hc hg _ hact he0 hb
  · have hno : ∀ {s : KState} {D : Set ℕ} {o N : ℕ} {M : DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N)},
        o / 2 ∉ D → ¬ Nonempty (KSubDM s D ∅ o M) := by
      rintro s D o N M ho ⟨K⟩
      have := (K.e M.outer).2.2
      rw [K.outer] at this
      exact ho this
    have hnoev : ∀ {s : ℕ → KState} {D : Set ℕ} {o N : ℕ}
        {M : DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N)}, o / 2 ∉ D →
        ¬ ∀ᶠ k in atTop, Nonempty (KSubDM (s k) D ∅ o M) := by
      intro s D o N M ho h
      obtain ⟨k, hk⟩ := h.exists
      exact hno ho hk
    have hl : sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ n (q t)) (fun t => hatEdgeId ξ n (q' t)) θ R
        (2 * hatEdgeId ξ n (q 0) + b) = none := by
      refine ofRel_eq_none_of_no_rep _ (fun N M h => hnoev ?_ h)
      change (2 * hatEdgeId ξ n (q 0) + b) / 2 ∉ sliceDSet (shiftSeq ξ 0) _ _ θ R
      rw [hD, show (2 * hatEdgeId ξ n (q 0) + b) / 2 = hatEdgeId ξ n (q 0) by omega]
      rintro ⟨e₁, he₁, he₁e⟩
      exact he0 (hatEdgeId_inj ξ n hc (hact _ he₁) ⟨i0, hi0⟩ he₁e ▸ he₁)
    have hr : sliceMap (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh (2 * q 0 + b) = none := by
      refine ofRel_eq_none_of_no_rep _ (fun N M h => hnoev ?_ h)
      change (2 * q 0 + b) / 2 ∉ sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) q q' θ Rh
      rwa [show (2 * q 0 + b) / 2 = q 0 by omega]
    rw [hl, hr]

end BipolarBusemann.Internal.Section4

end
