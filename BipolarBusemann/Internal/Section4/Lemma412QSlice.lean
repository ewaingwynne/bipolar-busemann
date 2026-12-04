module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412QClass
public import BipolarBusemann.Internal.Section4.Lemma412QGeod
public import BipolarBusemann.Internal.Section4.Lemma412QRegion
public import BipolarBusemann.Frozen.Quadrant.sliceH

/-!
# `HQuadCompare` (packet T6bF-2), part 4: the slices `H_k` of `M_{0,∞}` and of `M̂_{0,∞}` agree

Deterministic assembly at `n = 0`.  Given, for `j = k - 1, k`, vertices `a_j` of the quadrant map with their
q-most geodesics `q_j` (the data of `ae_qGeodY_hat`), the slice `sliceH left X (shiftSeq ξ 0) k` equals
`sliceH left X (Zhat (shiftSeq ξ 0)) k`:

* the coalescences agree (`coalescence_congr`, `hatEdgeId` is injective on active edges);
* the face regions correspond (`slice_region_iff`, from `bdLeak_faces_image`, the barrier equality and
  `bfh_forward`);
* the edge sets correspond (`sliceDSet_hat_image`) and `canonEdges` is the image under `hatEdgeId ξ 0`;
* the classes are equal (`ofRel_ksubDM_hat_canon`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant

theorem coalescence_congr {p q p' q' : ℕ → ℕ}
    (h : ∀ a b : ℕ, (∀ t, p (t + a) = q (t + b)) ↔ (∀ t, p' (t + a) = q' (t + b))) :
    coalescence? p q = coalescence? p' q' := by
  classical
  unfold coalescence?
  simp only [h]

theorem ofRel_eq_none_of_no_rep (R : (N : ℕ) → DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N) → Prop)
    (h : ∀ N M, ¬ R N M) : MapWM.ofRel R = none := by
  classical
  unfold MapWM.ofRel
  rw [dite_eq_right_iff]
  rintro ⟨c, ⟨N, M, hM, hR, -⟩, -⟩
  exact absurd hR (h N M)

variable {ξ : ℤ → Step}

/-- `canonEdges` at `n = 0` is the image under `hatEdgeId ξ 0`. -/
theorem canonEdges_eq_image (Dh : Set ℕ) (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e) :
    canonEdges (shiftSeq ξ ((0 : ℕ) : ℤ)) Dh = hatEdgeId ξ 0 '' Dh := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨_, hi, ?_⟩
    rw [hatEdgeId_lam, Nat.zero_add]
    rfl
  · rintro ⟨e₁, he₁, rfl⟩
    obtain ⟨i, rfl⟩ := hact e₁ he₁
    refine ⟨i, he₁, ?_⟩
    rw [hatEdgeId_lam, Nat.zero_add]
    rfl

/-- **The edge sets.** -/
theorem sliceDSet_hat_image (hc : CmpCtx ξ 0) (hg : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))))
    {q q' : ℕ → ℕ} {θ : ℕ × ℕ} {R Rh : Set ℕ}
    (hR : ∀ f, f ∈ R ↔ ∃ f' ∈ Rh, f = hatEdgeId ξ 0 f')
    (hRs : ∀ f' ∈ Rh, ∃ e s, faceSideHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e s = some f') :
    sliceDSet (shiftSeq ξ 0) (fun t => hatEdgeId ξ 0 (q t)) (fun t => hatEdgeId ξ 0 (q' t)) θ R =
      hatEdgeId ξ 0 '' sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh := by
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
    · refine Or.inr ⟨hatEdgeId ξ 0 f', (hR _).2 ⟨f', hf', rfl⟩, ?_⟩
      rcases hs with hs | hs
      · obtain ⟨i, rfl⟩ := bdLeak_quad_active hg hs
        exact Or.inl (faceSide_hat_to_half0 hc hs)
      · obtain ⟨i, rfl⟩ := bdLeak_quad_active hg hs
        exact Or.inr (faceSide_hat_to_half0 hc hs)

/-- The edge sets of the quadrant slice are active. -/
theorem sliceDSet_hat_active (hg : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))) {q q' : ℕ → ℕ} {θ : ℕ × ℕ}
    {Rh : Set ℕ} (hq : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q t))
    (hq' : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q' t)) :
    ∀ e ∈ sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh,
      IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e := by
  rintro e ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨f, -, hs | hs⟩)
  · exact hq t
  · exact hq' t
  · exact bdLeak_quad_active hg hs
  · exact bdLeak_quad_active hg hs

/-- **The class of the slice of `M_{0,∞}` equals the class of the slice of the quadrant `M̂_{0,∞}`.** -/
theorem sliceMap_hat_eq (hc : CmpCtx ξ 0) (hg : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))))
    {q q' : ℕ → ℕ} {θ : ℕ × ℕ} {R Rh : Set ℕ}
    (hq : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q t))
    (hq' : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q' t))
    (hR : ∀ f, f ∈ R ↔ ∃ f' ∈ Rh, f = hatEdgeId ξ 0 f')
    (hRs : ∀ f' ∈ Rh, ∃ e s, faceSideHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e s = some f') :
    sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ 0 (q t)) (fun t => hatEdgeId ξ 0 (q' t)) θ R
      (2 * hatEdgeId ξ 0 (q 0) + 1) =
    sliceMap (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh (2 * q 0 + 1) := by
  have hD := sliceDSet_hat_image hc hg (q := q) (q' := q') (θ := θ) hR hRs
  have hact := sliceDSet_hat_active hg (θ := θ) (Rh := Rh) hq hq'
  have hcan := canonEdges_eq_image (ξ := ξ) _ hact
  obtain ⟨i0, hi0⟩ := hq 0
  by_cases he0 : q 0 ∈ sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh
  · have h1 : sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ 0 (q t)) (fun t => hatEdgeId ξ 0 (q' t)) θ R
        (2 * hatEdgeId ξ 0 (q 0) + 1) =
        MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) k)
          (canonEdges (shiftSeq ξ ((0 : ℕ) : ℤ)) (sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh))
            ∅ (2 * hatEdgeId ξ 0 (q 0) + 1) M)) := by
      rw [hcan, ← hD]
      rfl
    have h2 : sliceMap (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh (2 * q 0 + 1) =
        MapWM.ofRel (fun _ M => ∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) m)
          (sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh) ∅ (2 * q 0 + 1) M)) := rfl
    rw [h1, h2]
    have hq0 : hatEdgeId ξ 0 (q 0) = lamId (shiftSeq ξ ((0 : ℕ) : ℤ)) (jdict (shiftSeq ξ ((0 : ℕ) : ℤ)) i0) := by
      rw [← hi0, hatEdgeId_lam, Nat.zero_add]
      rfl
    rw [hq0, ← hi0]
    rw [← hi0] at he0
    exact ofRel_ksubDM_hat_canon hc.hL hc.hR hg _ hact he0 (by norm_num)
  · -- the root dart is not in the edge set: no restriction exists on either side
    have hno : ∀ {s : KState} {D : Set ℕ} {o N : ℕ} {M : DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N)},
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
    have hl : sliceMap (shiftSeq ξ 0) (fun t => hatEdgeId ξ 0 (q t)) (fun t => hatEdgeId ξ 0 (q' t)) θ R
        (2 * hatEdgeId ξ 0 (q 0) + 1) = none := by
      refine ofRel_eq_none_of_no_rep _ (fun N M h => hnoev ?_ h)
      change (2 * hatEdgeId ξ 0 (q 0) + 1) / 2 ∉ sliceDSet (shiftSeq ξ 0) _ _ θ R
      rw [hD, show (2 * hatEdgeId ξ 0 (q 0) + 1) / 2 = hatEdgeId ξ 0 (q 0) by omega]
      rintro ⟨e₁, he₁, he₁e⟩
      exact he0 (hatEdgeId_inj ξ 0 hc (hact _ he₁) ⟨i0, hi0⟩ he₁e ▸ he₁)
    have hr : sliceMap (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh (2 * q 0 + 1) = none := by
      refine ofRel_eq_none_of_no_rep _ (fun N M h => hnoev ?_ h)
      change (2 * q 0 + 1) / 2 ∉ sliceDSet (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q' θ Rh
      rwa [show (2 * q 0 + 1) / 2 = q 0 by omega]
    rw [hl, hr]

/-- The face region of `sliceH` for the paths `p` (from `y_{k-1}`) and `q` (from `y_k`). -/
def sliceRegionH (ζ : ℕ → Step) (p q : ℕ → ℕ) : Set ℕ :=
  {f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
  {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) true}

/-- The first edge of an image path starts at the image vertex. -/
theorem edgeEnd_hat_half (hc : CmpCtx ξ 0) {a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))} {e : ℕ}
    (he : IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e)
    (h : edgeEnd (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e false = some a.1) :
    edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ 0 e) false = some (hatToHalf0 ξ 0 a).1 := by
  obtain ⟨i, rfl⟩ := he
  rw [edgeEnd_lamId] at h
  rw [hatEdgeId_lam, edgeEnd_lamId, hatToHalf0_endId hc a i false (Option.some.inj h)]
  rfl

/-- **The region of the slice of `M_{0,∞}` is the image of the region of the slice of `M̂_{0,∞}`.** -/
theorem slice_region_iff (hc : CmpCtx ξ 0) (hg : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))))
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i true))
    (left : Bool) (X : XDPKind)
    {a a' : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))} {q q' : ℕ → ℕ}
    (ha : HatReach ξ 0 a) (hta : HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1)
    (ha' : HatReach ξ 0 a') (hta' : HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a'.1)
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q)
    (hq' : IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a'.1 q') :
    ∀ f, f ∈ sliceRegionH (shiftSeq ξ 0) (fun t => hatEdgeId ξ 0 (q t)) (fun t => hatEdgeId ξ 0 (q' t)) ↔
      ∃ f' ∈ sliceRegionH (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) q q', f = hatEdgeId ξ 0 f' := by
  have hB := barrier_hat_eq hc hout false a ha hta
  have hB' := barrier_hat_eq hc hout false a' ha' hta'
  have e1 := edgeEnd_hat_half hc (a := a) (hq.1.2.1 0).1 hq.1.1
  have e2 := edgeEnd_hat_half hc (a := a') (hq'.1.2.1 0).1 hq'.1.1
  have hr : ∀ r : ℕ → ℕ, Set.range (fun t => hatEdgeId ξ 0 (r t)) = hatEdgeId ξ 0 '' Set.range r := by
    intro r; ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  have i1 := fun f hf => bfh_image_iff (y := (hatToHalf0 ξ 0 a).1) hc hg X hq.1 hB (f := f) hf
  have i2 := fun f hf => bfh_image_iff (y := (hatToHalf0 ξ 0 a').1) hc hg X hq'.1 hB' (f := f) hf
  intro f
  unfold sliceRegionH
  constructor
  · rintro ⟨⟨x, hx, hf1⟩, ⟨x', hx', hf2⟩⟩
    beta_reduce at hx hx' hf1 hf2
    rw [e1] at hx
    rw [e2] at hx'
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hx'
    rw [hr] at hf1 hf2
    have hf1' : f ∈ BetweenFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ 0 '' Set.range q)
        (hatEdgeId ξ 0 '' barEdges false (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1) (!false) := by
      rw [← hB]; exact hf1
    obtain ⟨f', hf', hff⟩ := bdLeak_faces_image hc hg false X hq.1 hf1'
    have hfa := bfh_face_active hc hg hf'
    refine ⟨f', ⟨⟨a.1, hq.1.1, hf'⟩, ⟨a'.1, hq'.1.1, fun hbad => hf2 ?_⟩⟩, hff⟩
    rw [hff]
    exact (i2 f' hfa).2 hbad
  · rintro ⟨f', ⟨⟨x, hx, hf1⟩, ⟨x', hx', hf2⟩⟩, rfl⟩
    have hx1 : x = a.1 := Option.some.inj (hx.symm.trans hq.1.1)
    have hx2 : x' = a'.1 := Option.some.inj (hx'.symm.trans hq'.1.1)
    subst hx1 hx2
    have hfa := bfh_face_active hc hg hf1
    refine ⟨⟨(hatToHalf0 ξ 0 a).1, e1, ?_⟩, ⟨(hatToHalf0 ξ 0 a').1, e2, fun hbad => hf2 ?_⟩⟩
    · rw [hr]
      exact (i1 f' hfa).2 hf1
    · beta_reduce at hbad
      rw [hr] at hbad
      exact (i2 f' hfa).1 hbad

end BipolarBusemann.Internal.Section4

end
