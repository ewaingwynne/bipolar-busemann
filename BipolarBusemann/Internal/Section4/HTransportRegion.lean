module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HTransportGeod
public import BipolarBusemann.Internal.Section4.Lemma412QRegion
public import BipolarBusemann.Internal.Section4.Lemma412QSlice
public import BipolarBusemann.Internal.Section4.SliceNCMain

/-!
# `HTransport`, part 2 (H3): the edge sets of the slices `H_k` and `G_{k+1}` are mirrored

Setting of `HTransportGeod`.  `p, q` are the q-most geodesics of `M(ẑ)` from `y_{k-1}, y_k`, `p', q'` their
mirror images in `M(ẑ')`, and `ι' p', ι' q'` the q̄-most geodesics of `M_{0,∞}(η)` from `x_k, x_{k+1}`.

* `betweenFaces_mirror_iff`: (T) as an equivalence.
* `between_empty_subset`: a barrier whose edges have the external face on their right does not change the
  right region.
* `rightFaces_cover`: if `P` lies in the closed left side of `Q`, every right face of `P` is a left or a right
  face of `Q`.
* `sliceEdges_mirror` (**H3**): an edge of `M(ẑ)` is an edge of the slice `H_k` (frozen region of `sliceH`) iff
  the image in `M_{0,∞}(η)` of its mirror edge is an edge of the slice `G_{k+1}` (region `Right ∩ Left`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

theorem between_empty_subset {ζ : ℕ → Step} {P B : Set ℕ}
    (hB : ∀ e ∈ B, faceSideHalf ζ e true = none) :
    BetweenFacesHalf ζ P ∅ false ⊆ BetweenFacesHalf ζ P B false := by
  rintro f ⟨e, he, -, f₀, hf₀, hr⟩
  refine ⟨e, he, fun hb => ?_, f₀, hf₀, ?_⟩
  · have h := hB e hb
    simp only [Bool.not_false] at hf₀
    rw [h] at hf₀
    exact absurd hf₀ (by simp)
  · have key : ∀ x y, FaceAdjHalf ζ (P ∪ ∅) x y → FaceAdjHalf ζ (P ∪ B) x y := by
      rintro x y ⟨e'', hn, h1, h2⟩
      refine ⟨e'', ?_, h1, h2⟩
      rintro (hp | hb)
      · exact hn (Or.inl hp)
      · rw [hB e'' hb] at h2
        exact absurd h2 (by simp)
    induction hr with
    | refl => exact ReflTransGen.refl
    | tail _ h ih =>
      refine ih.tail ?_
      rcases h with h | h
      · exact Or.inl (key _ _ h)
      · exact Or.inr (key _ _ h)

theorem rightFaces_cover {ζ : ℕ → Step} {P Q : Set ℕ} (hnc : P ⊆ SideEdgesHalf ζ Q true) {f : ℕ}
    (hf : f ∈ RightFacesHalf ζ P) : f ∈ LeftFacesHalf ζ Q ∨ f ∈ RightFacesHalf ζ Q := by
  obtain ⟨e, he, g₀, hg₀, hr⟩ := hf
  have claim0 : g₀ ∈ LeftFacesHalf ζ Q ∨ g₀ ∈ RightFacesHalf ζ Q := by
    by_cases heQ : e ∈ Q
    · exact Or.inr ⟨e, heQ, g₀, hg₀, ReflTransGen.refl⟩
    · rcases mem_sideEdges_left.mp (hnc he) with h | ⟨f', hf', hl | hr'⟩
      · exact absurd h heQ
      · exact Or.inl (leftFacesHalf_closed hf' (Or.inl ⟨e, heQ, hl, hg₀⟩))
      · rw [Option.some.inj (hg₀.symm.trans hr')]; exact Or.inl hf'
  induction hr with
  | refl => exact claim0
  | @tail b c _ hstep ih =>
    have key : ∀ (e'' : ℕ) (x y : ℕ), faceSideHalf ζ e'' false = some x → faceSideHalf ζ e'' true = some y →
        (x ∈ LeftFacesHalf ζ Q ∨ x ∈ RightFacesHalf ζ Q ∨ y ∈ LeftFacesHalf ζ Q ∨ y ∈ RightFacesHalf ζ Q) →
        (x ∈ LeftFacesHalf ζ Q ∨ x ∈ RightFacesHalf ζ Q) ∧ (y ∈ LeftFacesHalf ζ Q ∨ y ∈ RightFacesHalf ζ Q) := by
      intro e'' x y h1 h2 hxy
      by_cases heQ : e'' ∈ Q
      · exact ⟨Or.inl ⟨e'', heQ, x, h1, ReflTransGen.refl⟩, Or.inr ⟨e'', heQ, y, h2, ReflTransGen.refl⟩⟩
      · have hadj : FaceAdjHalf ζ Q x y := ⟨e'', heQ, h1, h2⟩
        rcases hxy with h | h | h | h
        · exact ⟨Or.inl h, Or.inl (leftFacesHalf_closed h (Or.inl hadj))⟩
        · exact ⟨Or.inr h, Or.inr (rightFacesHalf_closed h (Or.inl hadj))⟩
        · exact ⟨Or.inl (leftFacesHalf_closed h (Or.inr hadj)), Or.inl h⟩
        · exact ⟨Or.inr (rightFacesHalf_closed h (Or.inr hadj)), Or.inr h⟩
    rcases hstep with ⟨e'', -, h1, h2⟩ | ⟨e'', -, h1, h2⟩
    · exact (key e'' b c h1 h2 (by tauto)).2
    · exact (key e'' c b h1 h2 (by tauto)).1

theorem mem_sliceRegionH {ζ : ℕ → Step} {p q : ℕ → ℕ} {x y f : ℕ} (hx : edgeEnd ζ (p 0) false = some x)
    (hy : edgeEnd ζ (q 0) false = some y) :
    f ∈ sliceRegionH ζ p q ↔ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true ∧
      f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ y) true := by
  unfold sliceRegionH
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx, hy, Option.some.injEq, exists_eq_left']

section Mirror

variable {ξ η : ℤ → Step} {n n' : ℕ} {tm : ℤ ≃ ℤ}

theorem faceImg_symm {j k : ℤ} (h : FaceImg ξ η tm j k) : FaceImg η ξ tm.symm k j := by
  obtain ⟨t, σ, h1, h2⟩ := h
  exact ⟨tm t, !σ, h2, by simpa using h1⟩

/-- **(T) as an equivalence.** -/
theorem betweenFaces_mirror_iff (M : QMirror ξ η n n' tm) {P P' B B' : Set ℕ}
    (hP : SetCorr ξ η n n' tm P P') (hB : SetCorr ξ η n n' tm B B') (c : Bool) {j j' : ℕ}
    (himg : FaceImg ξ η tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
      ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ))) :
    lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c ↔
      lamId (Zhat (shiftSeq η (n' : ℤ))) j' ∈ BetweenFacesHalf (Zhat (shiftSeq η (n' : ℤ))) P' B' (!c) := by
  constructor
  · intro h
    obtain ⟨j₁, j₁', hj, himg₁, hmem⟩ := betweenFaces_mirror M hP hB h
    obtain rfl := KState.lamId_inj _ hj
    have e1 : jdict (shiftSeq η (n' : ℤ)) j₁' = jdict (shiftSeq η (n' : ℤ)) j' := by
      have := faceImg_unique M himg₁ himg
      omega
    rw [← canon_jdict_inj M.hc'.hL M.hc'.hR e1]
    exact hmem
  · intro h
    obtain ⟨j₂, j₂', hj, himg₂, hmem⟩ := betweenFaces_mirror M.symm hP.symm hB.symm h
    obtain rfl := KState.lamId_inj _ hj
    have e1 : jdict (shiftSeq ξ (n : ℤ)) j₂' = jdict (shiftSeq ξ (n : ℤ)) j := by
      have := faceImg_unique M.symm himg₂ (faceImg_symm himg)
      omega
    rw [Bool.not_not, canon_jdict_inj M.hc.hL M.hc.hR e1] at hmem
    exact hmem

end Mirror

section Slice

variable {ξ η : ℤ → Step} {n n' : ℕ} {I : MirrorPlaneIso ξ η}

/-- **(H3).**  The edge sets of the slices are mirrored. -/
theorem sliceEdges_mirror (Mv : QMirrorV ξ η n n' I) {left : Bool} {X : XDPKind}
    {a a₂ : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))} {b b₂ : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    {p q p' q' : ℕ → ℕ} (θ : ℕ × ℕ)
    (ha : HatReach ξ n a) (hb : HatReach η n' b)
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ))
    (ha₂ : HatReach ξ n a₂) (hb₂ : HatReach η n' b₂)
    (hab₂ : hatPlaneVtx η (n' : ℤ) b₂ = I.vtx (hatPlaneVtx ξ (n : ℤ) a₂ : Vtx ξ))
    (hp : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p)
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a₂.1 q)
    (hp' : IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b.1 p')
    (hq' : IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b₂.1 q')
    (hpp : ∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m)) (hqq : ∀ m, EdgeCorr ξ η n n' I.tm (q m) (q' m))
    (hJ : RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') ∩
      LeftFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') = ∅)
    (hnc : hatEdgeId η n' '' Set.range p' ⊆
      SideEdgesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') true)
    (hback : ∀ f ∈ RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range p'),
      ∃ f' e s, faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) e s = some f' ∧ f = hatEdgeId η n' f')
    (hbdy : ∀ e ∈ hatEdgeId η n' '' rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1,
      faceSideHalf (shiftSeq η 0) e true = none)
    (hbdy₂ : ∀ e ∈ hatEdgeId η n' '' rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b₂.1,
      faceSideHalf (shiftSeq η 0) e true = none)
    {e e' : ℕ} (hcorr : EdgeCorr ξ η n n' I.tm e e') :
    e ∈ sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) p q θ (sliceRegionH (Zhat (shiftSeq ξ (n : ℤ))) p q) ↔
      hatEdgeId η n' e' ∈ sliceDSet (shiftSeq η 0) (fun t => hatEdgeId η n' (p' t))
        (fun t => hatEdgeId η n' (q' t)) θ
        (RightFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (p' t)) ∩
          LeftFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (q' t))) := by
  have M := Mv.M
  have hrp : Set.range (fun t => hatEdgeId η n' (p' t)) = hatEdgeId η n' '' Set.range p' := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  have hrq : Set.range (fun t => hatEdgeId η n' (q' t)) = hatEdgeId η n' '' Set.range q' := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  rw [hrp, hrq]
  have hPa' : ∀ e ∈ Set.range p', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e := by
    rintro _ ⟨m, rfl⟩; exact (hp'.1.2.1 m).1
  have hQa' : ∀ e ∈ Set.range q', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e := by
    rintro _ ⟨m, rfl⟩; exact (hq'.1.2.1 m).1
  have hBp := barrier_at_false Mv hab ha hb
  have hBq := barrier_at_false Mv hab₂ ha₂ hb₂
  have hPc := setCorr_range M hpp
  have hQc := setCorr_range M hqq
  have regP := fun (j j' : ℕ) (h : FaceImg ξ η I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
      ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ))) => betweenFaces_mirror_iff M hPc hBp true h
  have regQ := fun (j j' : ℕ) (h : FaceImg ξ η I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
      ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j' : ℕ))) => betweenFaces_mirror_iff M hQc hBq true h
  -- the regions of `M(ẑ')` and of `M_{0,∞}(η)`
  have half : ∀ {x : ℕ} {r' : ℕ → ℕ}, IsInfGeodesic X (Zhat (shiftSeq η (n' : ℤ))) x r' →
      (∀ e ∈ hatEdgeId η n' '' rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) x,
        faceSideHalf (shiftSeq η 0) e true = none) → ∀ j' : ℕ,
      (hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) j') ∈
          RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range r') ↔
        lamId (Zhat (shiftSeq η (n' : ℤ))) j' ∈ BetweenFacesHalf (Zhat (shiftSeq η (n' : ℤ))) (Set.range r')
          (rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) x) false) := by
    intro x r' hr' hbd j'
    have hra : ∀ e ∈ Set.range r', IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e := by
      rintro _ ⟨m, rfl⟩; exact (hr'.2.1 m).1
    have hba : ∀ e ∈ rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) x,
        IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) e := by
      rintro e ⟨m, hm⟩; exact rightPathHalf_active _ m x e hm
    constructor
    · intro h
      rw [rightFacesHalf_eq_between] at h
      have h2 := between_empty_subset hbd h
      obtain ⟨f', hf', hff⟩ := bdLeak_faces_image M.hc' M.hg' true X hr' h2
      have := hatEdgeId_inj η n' M.hc' ⟨j', rfl⟩ (bfh_face_active M.hc' M.hg' hf') hff
      rw [this]
      exact hf'
    · intro h
      exact betweenFaces_false_subset _ _ _ (betweenFaces_map M.hc' hra hba false h)
  have hP0 := half hp'.1 hbdy
  have hQ0 := half hq'.1 hbdy₂
  have hxa := hp.1.1
  have hxa₂ := hq.1.1
  obtain ⟨i, i', rfl, rfl, ht⟩ := hcorr
  have hc0 : EdgeCorr ξ η n n' I.tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)
      (lamId (Zhat (shiftSeq η (n' : ℤ))) i') := ⟨i, i', rfl, rfl, ht⟩
  constructor
  · rintro ((⟨t, ht1, h⟩ | ⟨t, ht2, h⟩) | ⟨f, hf, hs⟩)
    · have := EdgeCorr.right_unique M (h ▸ hpp t) hc0
      exact Or.inl (Or.inl ⟨t, ht1, congrArg (hatEdgeId η n') this⟩)
    · have := EdgeCorr.right_unique M (h ▸ hqq t) hc0
      exact Or.inl (Or.inr ⟨t, ht2, congrArg (hatEdgeId η n') this⟩)
    · rw [mem_sliceRegionH hxa hxa₂] at hf
      obtain ⟨σ, hσ⟩ : ∃ σ, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ =
          some f := by
        rcases hs with hs | hs
        · exact ⟨false, hs⟩
        · exact ⟨true, hs⟩
      obtain ⟨j, i₂', j', rfl, ht2, hs2, himg⟩ := quad_side_mirror M hσ
      have e2 : jdict (shiftSeq η (n' : ℤ)) i₂' = jdict (shiftSeq η (n' : ℤ)) i' := by
        rw [ht] at ht2
        omega
      rw [canon_jdict_inj M.hc'.hL M.hc'.hR e2] at hs2
      have h1 := (regP j j' himg).1 hf.1
      have h2 : lamId (Zhat (shiftSeq η (n' : ℤ))) j' ∉ BetweenFacesHalf (Zhat (shiftSeq η (n' : ℤ)))
          (Set.range q') (rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b₂.1) false :=
        fun h => hf.2 ((regQ j j' himg).2 h)
      have hFR := (hP0 j').2 h1
      have hFL : hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) j') ∈
          LeftFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') := by
        rcases rightFaces_cover hnc hFR with h | h
        · exact h
        · exact absurd ((hQ0 j').1 h) h2
      have hside := faceSide_hat_to_half0 M.hc' hs2
      refine Or.inr ⟨_, ⟨hFR, hFL⟩, ?_⟩
      cases σ
      · exact Or.inr hside
      · exact Or.inl hside
  · rintro ((⟨t, ht1, h⟩ | ⟨t, ht2, h⟩) | ⟨F, hF, hs⟩)
    · have h2 := hatEdgeId_inj η n' M.hc' (hPa' _ ⟨t, rfl⟩) ⟨i', rfl⟩ h
      have := EdgeCorr.left_unique M (h2 ▸ hpp t) hc0
      exact Or.inl (Or.inl ⟨t, ht1, this⟩)
    · have h2 := hatEdgeId_inj η n' M.hc' (hQa' _ ⟨t, rfl⟩) ⟨i', rfl⟩ h
      have := EdgeCorr.left_unique M (h2 ▸ hqq t) hc0
      exact Or.inl (Or.inr ⟨t, ht2, this⟩)
    · obtain ⟨f', e₀, s₀, h0, rfl⟩ := hback F hF.1
      obtain ⟨t0, x0, y0, -, hf't, -⟩ := faceSide_origin _ h0
      subst hf't
      obtain ⟨τ, hτ⟩ : ∃ τ, faceSideHalf (shiftSeq η 0)
          (hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) i')) τ =
          some (hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) (t0 + 1))) := by
        rcases hs with hs | hs
        · exact ⟨false, hs⟩
        · exact ⟨true, hs⟩
      obtain ⟨e₁, he₁, hee, hs₁⟩ := bdLeak_face_image M.hc' M.hg' h0 hτ
      have he₁' := hatEdgeId_inj η n' M.hc' ⟨i', rfl⟩ he₁ hee
      rw [← he₁'] at hs₁
      obtain ⟨j₀', i₂, j, hj, ht2, hs2, himg'⟩ := quad_side_mirror M.symm hs₁
      obtain rfl := KState.lamId_inj _ hj
      have e2 : jdict (shiftSeq ξ (n : ℤ)) i₂ = jdict (shiftSeq ξ (n : ℤ)) i := by
        rw [← ht, Equiv.symm_apply_apply] at ht2
        omega
      rw [canon_jdict_inj M.hc.hL M.hc.hR e2] at hs2
      have himg : FaceImg ξ η I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))
          ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) (t0 + 1) : ℕ)) := faceImg_symm himg'
      have m1 := (regP j (t0 + 1) himg).2 ((hP0 (t0 + 1)).1 hF.1)
      have m2 : lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∉ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ)))
          (Set.range q) (leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a₂.1) true := by
        intro h
        have h3 := (hQ0 (t0 + 1)).2 ((regQ j (t0 + 1) himg).1 h)
        have : hatEdgeId η n' (lamId (Zhat (shiftSeq η (n' : ℤ))) (t0 + 1)) ∈
            RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') ∩
              LeftFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') := ⟨h3, hF.2⟩
        rw [hJ] at this
        exact this
      refine Or.inr ⟨_, (mem_sliceRegionH hxa hxa₂).2 ⟨m1, m2⟩, ?_⟩
      cases τ
      · exact Or.inr hs2
      · exact Or.inl hs2

end Slice

end BipolarBusemann.Internal.Section4

end
