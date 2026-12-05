module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SideMirrorRegion
public import BipolarBusemann.Internal.Section4.BdCoreRootCore
public import BipolarBusemann.Internal.Section4.BdDictFinal2
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod

/-!
# `SideMirror`: the q-most geodesics of the mirrored quadrants correspond (S2)

Setting of `SideMirrorRegion`, with a mirror plane isomorphism `I` (`tm = I.tm`).

* `QMirrorV`: `QMirror` together with the root identification, the rightmost out-edges of the two roots, and
  the absence of sinks; `ae_qMirrorV` is its non-vacuity.
* `quad_end_iff`, `mirror_end_iff`, `mirror_root_iff`: vertices of `M(ẑ)`, `M(ẑ')` through plane times.
* `quad_dist_mirror`: XDP distances in `M(ẑ)` and `M(ẑ')` agree (quiver embeddings `usedHPEmbHalf`,
  `hatPlaneQEmb`, `mirrorSubQEmb'`).
* `geod_mirror`, `geod_mirror_symm`: infinite geodesics from the roots correspond.
* `quad_leftPath_plane`, `quad_rightPath_plane`: the leftmost/rightmost paths of `M(ẑ)` in plane times;
  `barrier_corr_true`, `barrier_corr_false`: the barriers of Definition 3.5 are mirrored.
* `betweenEdges_mirror`, `qmost_mirror`: the q-most geodesic is carried to the q̄-most geodesic.
* `geodMirror`: (S2), and **`sideMirror`**: `SideMirror W xdp left`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- `QMirror` with the vertex data of a mirror plane isomorphism. -/
structure QMirrorV (ξ η : ℤ → Step) (n n' : ℕ) (I : MirrorPlaneIso ξ η) : Prop where
  M : QMirror ξ η n n' I.tm
  root : (Quot.mk (Glue η) (I.tm (n : ℤ), false) : Vtx η) = Quot.mk (Glue η) ((n' : ℤ), false)
  rroot : rightOutPlane ξ (n : ℤ) false = some (n : ℤ)
  rroot' : rightOutPlane η (n' : ℤ) false = some (n' : ℤ)
  out : ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1
  out' : ∀ a : UsedHP (Zhat (shiftSeq η (n' : ℤ))), HasOut (Zhat (shiftSeq η (n' : ℤ))) a.1

section Dict

variable {ξ : ℤ → Step} {n : ℕ}

theorem quad_end_iff (hc : CmpCtx ξ n) (i i₂ : ℕ) (σ σ₂ : Bool) :
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = endId (Zhat (shiftSeq ξ (n : ℤ))) i₂ σ₂ ↔
      (Quot.mk (Glue ξ) ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) : Vtx ξ) =
        Quot.mk (Glue ξ) ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₂ : ℕ), σ₂) := by
  rw [quot_eq_iff_endId]
  exact (canon_endId_iff hc.hL hc.hR i i₂ σ σ₂).symm

theorem quad_leftOut_plane (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool} (hr : HatReach ξ n (usedEnd ξ n i σ))
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ)) :
    ∃ j, leftOutHalf (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      leftOutPlane ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) σ =
        some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
  obtain ⟨j, h1, h2⟩ := leftOut_hat_prime hc hr ht
  obtain ⟨t, j', hp, hnt, -⟩ := bd_left_plane_data hc hr
  have hN1 := leftOut_half_plane_nodef hc.hO hc.hV hp hnt
  rw [h2] at hN1
  have hjj := KState.lamId_inj _ (Option.some.inj hN1)
  refine ⟨j, h1, ?_⟩
  rw [hp]
  congr 1
  omega

theorem quad_rightOut_plane (hc : CmpCtx ξ n) (hroot : rightOutPlane ξ (n : ℤ) false = some (n : ℤ))
    {i : ℕ} {σ : Bool} (hr : HatReach ξ n (usedEnd ξ n i σ))
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ)) :
    ∃ j, rightOutHalf (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      rightOutPlane ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) σ =
        some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
  by_cases hne : endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false
  · refine ⟨0, by rw [hne]; exact rightOutHalf_root _, ?_⟩
    have hq := (quad_end_iff hc i 0 σ false).1 hne
    have hg := (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hq
    have := rightOutPlane_glue ξ hg
    simp only [jdict_zero, Nat.cast_zero, add_zero] at this ⊢
    rw [this, hroot]
  · obtain ⟨j, h1, h2⟩ := rightOut_hat_prime_of_ne hc hr hne ht
    obtain ⟨t, j', hp, hnt, -⟩ := bd_right_plane_data hc hr hne
    have hN1 := rightOut_half_plane_nodef hc.hO hc.hV hp hnt
    rw [h2] at hN1
    have hjj := KState.lamId_inj _ (Option.some.inj hN1)
    refine ⟨j, h1, ?_⟩
    rw [hp]
    congr 1
    omega

theorem quad_leftPath_plane (hc : CmpCtx ξ n)
    (hout : ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∀ (m i : ℕ) (σ : Bool), HatReach ξ n (usedEnd ξ n i σ) →
      ∃ j, leftPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
          some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
        leftPathPlane ξ m ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) =
          some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
  intro m
  induction m with
  | zero =>
    intro i σ hr
    exact quad_leftOut_plane hc hr (hout (usedEnd ξ n i σ))
  | succ m ih =>
    intro i σ hr
    obtain ⟨j, h1, h2⟩ := quad_leftOut_plane hc hr (hout (usedEnd ξ n i σ))
    have htail := (leftOutHalf_spec _ h1).2
    rw [edgeEnd_lamId] at htail
    obtain ⟨j2, g1, g2⟩ := ih j true (hatReach_head hc hr (Option.some.inj htail))
    refine ⟨j2, ?_, ?_⟩
    · simp only [leftPathHalf, h1, Option.bind_some, edgeEnd_lamId]
      exact g1
    · simp only [leftPathPlane, h2, Option.bind_some]
      exact g2

theorem quad_rightPath_plane (hc : CmpCtx ξ n) (hroot : rightOutPlane ξ (n : ℤ) false = some (n : ℤ))
    (hout : ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∀ (m i : ℕ) (σ : Bool), HatReach ξ n (usedEnd ξ n i σ) →
      ∃ j, rightPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
          some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
        rightPathPlane ξ m ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) =
          some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
  intro m
  induction m with
  | zero =>
    intro i σ hr
    exact quad_rightOut_plane hc hroot hr (hout (usedEnd ξ n i σ))
  | succ m ih =>
    intro i σ hr
    obtain ⟨j, h1, h2⟩ := quad_rightOut_plane hc hroot hr (hout (usedEnd ξ n i σ))
    have htail := rightOutHalf_tail h1
    rw [edgeEnd_lamId] at htail
    obtain ⟨j2, g1, g2⟩ := ih j true (hatReach_head hc hr (Option.some.inj htail))
    refine ⟨j2, ?_, ?_⟩
    · simp only [rightPathHalf, h1, Option.bind_some, edgeEnd_lamId]
      exact g1
    · simp only [rightPathPlane, h2, Option.bind_some]
      exact g2

/-- Transfer of an infinite geodesic from the root along index sequences with matching vertices and
distances. -/
theorem geod_transfer {X : XDPKind} {ζ ζ' : ℕ → Step} {i i' : ℕ → ℕ}
    (hroot : endId ζ (i 0) false = endId ζ 0 false → endId ζ' (i' 0) false = endId ζ' 0 false)
    (hend : ∀ m, endId ζ (i m) true = endId ζ (i (m + 1)) false →
      endId ζ' (i' m) true = endId ζ' (i' (m + 1)) false)
    (hdist : ∀ a b, XDPKind.dist (V := HalfPlane ζ) X (endId ζ (i a) false) (endId ζ (i b) true) =
      XDPKind.dist (V := HalfPlane ζ') X (endId ζ' (i' a) false) (endId ζ' (i' b) true))
    (h : IsInfGeodesic X ζ 0 (fun m => lamId ζ (i m))) :
    IsInfGeodesic X ζ' 0 (fun m => lamId ζ' (i' m)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun m => ⟨⟨i' m, rfl⟩, ?_⟩, fun a b hab => ?_⟩
  · simp only [edgeEnd_lamId] at h1 ⊢
    have e := Option.some.inj h1
    rw [← endId_zero_false ζ'] 
    exact congrArg some (hroot (by rw [e, endId_zero_false]))
  · have e := (h2 m).2
    simp only [edgeEnd_lamId] at e ⊢
    exact congrArg some (hend m (Option.some.inj e))
  · obtain ⟨u, v, hu, hv, hd⟩ := h3 a b hab
    simp only [edgeEnd_lamId] at hu hv
    obtain rfl := Option.some.inj hu
    obtain rfl := Option.some.inj hv
    refine ⟨_, _, edgeEnd_lamId _ _ _, edgeEnd_lamId _ _ _, ?_⟩
    rw [← hdist a b]
    exact hd

end Dict

section Mirror

variable {ξ η : ℤ → Step} {n n' : ℕ} {I : MirrorPlaneIso ξ η}

theorem mirror_end_iff (Mv : QMirrorV ξ η n n' I) {i i₂ i' i₂' : ℕ} (σ σ₂ : Bool)
    (h1 : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ))
    (h2 : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₂ : ℕ)) =
      (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i₂' : ℕ)) :
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = endId (Zhat (shiftSeq ξ (n : ℤ))) i₂ σ₂ ↔
      endId (Zhat (shiftSeq η (n' : ℤ))) i' σ = endId (Zhat (shiftSeq η (n' : ℤ))) i₂' σ₂ := by
  rw [quad_end_iff Mv.M.hc, quad_end_iff Mv.M.hc', ← h1, ← h2]
  constructor
  · intro h
    exact congrArg I.vtx h
  · intro h
    exact I.vtx_bijective.1 h

theorem mirror_root_iff (Mv : QMirrorV ξ η n n' I) {i i' : ℕ} (σ : Bool)
    (h1 : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ)) :
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false ↔
      endId (Zhat (shiftSeq η (n' : ℤ))) i' σ = endId (Zhat (shiftSeq η (n' : ℤ))) 0 false := by
  rw [quad_end_iff Mv.M.hc, quad_end_iff Mv.M.hc', ← h1]
  simp only [jdict_zero, Nat.cast_zero, add_zero]
  rw [← Mv.root]
  constructor
  · intro h
    exact congrArg I.vtx h
  · intro h
    exact I.vtx_bijective.1 h

theorem quad_dist_mirror (Mv : QMirrorV ξ η n n' I) (X : XDPKind) {a b a' b' : ℕ} (σ τ : Bool)
    (ha : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) a : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) a' : ℕ))
    (hb : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) b : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) b' : ℕ)) :
    XDPKind.dist (V := HalfPlane (Zhat (shiftSeq ξ (n : ℤ)))) X
        (endId (Zhat (shiftSeq ξ (n : ℤ))) a σ) (endId (Zhat (shiftSeq ξ (n : ℤ))) b τ) =
      XDPKind.dist (V := HalfPlane (Zhat (shiftSeq η (n' : ℤ)))) X
        (endId (Zhat (shiftSeq η (n' : ℤ))) a' σ) (endId (Zhat (shiftSeq η (n' : ℤ))) b' τ) := by
  have hc := Mv.M.hc
  have hc' := Mv.M.hc'
  have e1 := (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).dist X (usedEnd ξ n a σ) (usedEnd ξ n b τ)
  have e2 := (hatPlaneQEmb hc.hL hc.hR hc.hlink).dist X (usedEnd ξ n a σ) (usedEnd ξ n b τ)
  have e1' := (usedHPEmbHalf (Zhat (shiftSeq η (n' : ℤ)))).dist X (usedEnd η n' a' σ) (usedEnd η n' b' τ)
  have e2' := (hatPlaneQEmb hc'.hL hc'.hR hc'.hlink).dist X (usedEnd η n' a' σ) (usedEnd η n' b' τ)
  have e3 := (mirrorSubQEmb' I Mv.M.geo).dist X (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n a σ))
    (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n b τ))
  simp only [mirrorSubQEmb'_f] at e3
  have hva : hatPlaneVtx η (n' : ℤ) (usedEnd η n' a' σ) =
      toSub η (hatEdges η (n' : ℤ)) (I.vtx (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n a σ) : Vtx ξ)) := by
    rw [hatPlaneVtx_eq hc'.hL hc'.hR (u := usedEnd η n' a' σ) (i := a') (σ := σ) rfl,
      hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n a σ) (i := a) (σ := σ) rfl, ← ha]
    rfl
  have hvb : hatPlaneVtx η (n' : ℤ) (usedEnd η n' b' τ) =
      toSub η (hatEdges η (n' : ℤ)) (I.vtx (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n b τ) : Vtx ξ)) := by
    rw [hatPlaneVtx_eq hc'.hL hc'.hR (u := usedEnd η n' b' τ) (i := b') (σ := τ) rfl,
      hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n b τ) (i := b) (σ := τ) rfl, ← hb]
    rfl
  have E : XDPKind.dist (V := HalfPlane (Zhat (shiftSeq ξ (n : ℤ)))) X
      (endId (Zhat (shiftSeq ξ (n : ℤ))) a σ) (endId (Zhat (shiftSeq ξ (n : ℤ))) b τ) =
      XDPKind.dist (V := PlaneSubV ξ (hatEdges ξ (n : ℤ))) X (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n a σ))
        (hatPlaneVtx ξ (n : ℤ) (usedEnd ξ n b τ)) := e1.trans e2.symm
  have E' : XDPKind.dist (V := HalfPlane (Zhat (shiftSeq η (n' : ℤ)))) X
      (endId (Zhat (shiftSeq η (n' : ℤ))) a' σ) (endId (Zhat (shiftSeq η (n' : ℤ))) b' τ) =
      XDPKind.dist (V := PlaneSubV η (hatEdges η (n' : ℤ))) X (hatPlaneVtx η (n' : ℤ) (usedEnd η n' a' σ))
        (hatPlaneVtx η (n' : ℤ) (usedEnd η n' b' τ)) := e1'.trans e2'.symm
  rw [E, E', hva, hvb]
  exact e3.symm

theorem geod_mirror (Mv : QMirrorV ξ η n n' I) {X : XDPKind} {r r' : ℕ → ℕ}
    (hrr : ∀ m, EdgeCorr ξ η n n' I.tm (r m) (r' m))
    (h : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 r) :
    IsInfGeodesic X (Zhat (shiftSeq η (n' : ℤ))) 0 r' := by
  choose i i' hi hi' ht using hrr
  obtain rfl : r = fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (i m) := funext hi
  obtain rfl : r' = fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (i' m) := funext hi'
  exact geod_transfer (fun h0 => (mirror_root_iff Mv false (ht 0)).1 h0)
    (fun m hm => (mirror_end_iff Mv true false (ht m) (ht (m + 1))).1 hm)
    (fun a b => quad_dist_mirror Mv X false true (ht a) (ht b)) h

theorem geod_mirror_symm (Mv : QMirrorV ξ η n n' I) {X : XDPKind} {r r' : ℕ → ℕ}
    (hrr : ∀ m, EdgeCorr ξ η n n' I.tm (r m) (r' m))
    (h : IsInfGeodesic X (Zhat (shiftSeq η (n' : ℤ))) 0 r') :
    IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 r := by
  choose i i' hi hi' ht using hrr
  obtain rfl : r = fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (i m) := funext hi
  obtain rfl : r' = fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (i' m) := funext hi'
  exact geod_transfer (fun h0 => (mirror_root_iff Mv false (ht 0)).2 h0)
    (fun m hm => (mirror_end_iff Mv true false (ht m) (ht (m + 1))).2 hm)
    (fun a b => (quad_dist_mirror Mv X false true (ht a) (ht b)).symm) h

theorem setCorr_range (M : QMirror ξ η n n' I.tm) {p p' : ℕ → ℕ}
    (hpp : ∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m)) :
    SetCorr ξ η n n' I.tm (Set.range p) (Set.range p') := by
  intro e e' hc
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, EdgeCorr.right_unique M (hpp m) hc⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, EdgeCorr.left_unique M (hpp m) hc⟩

/-- The rightmost path from the root of `M(ẑ)` is mirrored to the leftmost path from the root of `M(ẑ')`. -/
theorem barrier_corr_true (Mv : QMirrorV ξ η n n' I) :
    SetCorr ξ η n n' I.tm (rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0)
      (leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0) := by
  have hR : ∀ m, ∃ j, rightPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m 0 =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      rightPathPlane ξ m ((n : ℤ), false) = some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
    intro m
    have := quad_rightPath_plane Mv.M.hc Mv.rroot Mv.out m 0 false (hatReach_root Mv.M.hc)
    simpa only [jdict_zero, Nat.cast_zero, add_zero, endId_zero_false] using this
  have hL : ∀ m, ∃ j, leftPathHalf (Zhat (shiftSeq η (n' : ℤ))) m 0 =
        some (lamId (Zhat (shiftSeq η (n' : ℤ))) j) ∧
      leftPathPlane η m ((n' : ℤ), false) = some ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j : ℕ)) := by
    intro m
    have := quad_leftPath_plane Mv.M.hc' Mv.out' m 0 false (hatReach_root Mv.M.hc')
    simpa only [jdict_zero, Nat.cast_zero, add_zero, endId_zero_false] using this
  choose j hj1 hj2 using hR
  choose j' hj1' hj2' using hL
  have hg : Glue η (I.tm (n : ℤ), false) ((n' : ℤ), false) :=
    (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 Mv.root
  have hcorr : ∀ m, EdgeCorr ξ η n n' I.tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m))
      (lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m)) := by
    intro m
    refine ⟨j m, j' m, rfl, rfl, ?_⟩
    have h := I.toMirrorSel.rightPath m ((n : ℤ), false)
    rw [hj2 m, leftPathPlane_glue η m hg, hj2' m] at h
    exact Option.some.inj h
  have e1 : rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0 =
      Set.range fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1 m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1 m⟩
  have e2 : leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0 =
      Set.range fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1' m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1' m⟩
  rw [e1, e2]
  exact setCorr_range Mv.M hcorr

/-- The leftmost path from the root of `M(ẑ)` is mirrored to the rightmost path from the root of `M(ẑ')`. -/
theorem barrier_corr_false (Mv : QMirrorV ξ η n n' I) :
    SetCorr ξ η n n' I.tm (leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0)
      (rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0) := by
  have hL : ∀ m, ∃ j, leftPathHalf (Zhat (shiftSeq ξ (n : ℤ))) m 0 =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      leftPathPlane ξ m ((n : ℤ), false) = some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
    intro m
    have := quad_leftPath_plane Mv.M.hc Mv.out m 0 false (hatReach_root Mv.M.hc)
    simpa only [jdict_zero, Nat.cast_zero, add_zero, endId_zero_false] using this
  have hR : ∀ m, ∃ j, rightPathHalf (Zhat (shiftSeq η (n' : ℤ))) m 0 =
        some (lamId (Zhat (shiftSeq η (n' : ℤ))) j) ∧
      rightPathPlane η m ((n' : ℤ), false) = some ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) j : ℕ)) := by
    intro m
    have := quad_rightPath_plane Mv.M.hc' Mv.rroot' Mv.out' m 0 false (hatReach_root Mv.M.hc')
    simpa only [jdict_zero, Nat.cast_zero, add_zero, endId_zero_false] using this
  choose j hj1 hj2 using hL
  choose j' hj1' hj2' using hR
  have hg : Glue η (I.tm (n : ℤ), false) ((n' : ℤ), false) :=
    (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 Mv.root
  have hcorr : ∀ m, EdgeCorr ξ η n n' I.tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m))
      (lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m)) := by
    intro m
    refine ⟨j m, j' m, rfl, rfl, ?_⟩
    have h := I.toMirrorSel.leftPath m ((n : ℤ), false)
    rw [hj2 m, rightPathPlane_glue η m hg, hj2' m] at h
    exact Option.some.inj h
  have e1 : leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0 =
      Set.range fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1 m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1 m⟩
  have e2 : rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0 =
      Set.range fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1' m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1' m⟩
  rw [e1, e2]
  exact setCorr_range Mv.M hcorr

/-- **Mirror of a closed region between a path and a barrier.** -/
theorem betweenEdges_mirror {tm : ℤ ≃ ℤ} (M : QMirror ξ η n n' tm) {P P' B B' : Set ℕ}
    (hP : SetCorr ξ η n n' tm P P') (hB : SetCorr ξ η n n' tm B B') {c : Bool} {e e' : ℕ}
    (hcorr : EdgeCorr ξ η n n' tm e e')
    (he : e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c) :
    e' ∈ BetweenEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) P' B' (!c) := by
  rcases he with he | he | ⟨f, hf, hs⟩
  · exact Or.inl ((hP _ _ hcorr).1 he)
  · exact Or.inr (Or.inl ((hB _ _ hcorr).1 he))
  · obtain ⟨j, j', rfl, himg, hf'⟩ := betweenFaces_mirror M hP hB hf
    obtain ⟨i, i', rfl, rfl, ht⟩ := hcorr
    have key : ∀ σ : Bool, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) →
        faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) (lamId (Zhat (shiftSeq η (n' : ℤ))) i') (!σ) =
          some (lamId (Zhat (shiftSeq η (n' : ℤ))) j') := by
      intro σ h
      obtain ⟨j2, i2', j2', hj2, ht2, hs2, him2⟩ := quad_side_mirror M h
      obtain rfl := KState.lamId_inj _ hj2
      have e1 : jdict (shiftSeq η (n' : ℤ)) j2' = jdict (shiftSeq η (n' : ℤ)) j' := by
        have := faceImg_unique M him2 himg
        omega
      have e2 : jdict (shiftSeq η (n' : ℤ)) i2' = jdict (shiftSeq η (n' : ℤ)) i' := by
        rw [ht] at ht2
        omega
      rw [canon_jdict_inj M.hc'.hL M.hc'.hR e1, canon_jdict_inj M.hc'.hL M.hc'.hR e2] at hs2
      exact hs2
    refine Or.inr (Or.inr ⟨_, hf', ?_⟩)
    rcases hs with hs | hs
    · exact Or.inr (key false hs)
    · exact Or.inl (key true hs)

/-- **The q-most geodesic from the root of `M(ẑ)` is carried to the q̄-most geodesic from the root of
`M(ẑ')`.** -/
theorem qmost_mirror (Mv : QMirrorV ξ η n n' I) {left : Bool} {X : XDPKind} {p p' : ℕ → ℕ}
    (hpp : ∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m))
    (hp : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 p) :
    IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) 0 p' := by
  refine ⟨geod_mirror Mv hpp hp.1, fun r' hr' m => ?_⟩
  have hex : ∀ m, ∃ e, EdgeCorr ξ η n n' I.tm e (r' m) := by
    intro m
    obtain ⟨i', hi'⟩ := (hr'.2.1 m).1
    obtain ⟨i, hi⟩ := edgeCorr_exists Mv.M.symm i'
    refine ⟨lamId (Zhat (shiftSeq ξ (n : ℤ))) i, i, i', rfl, hi'.symm, ?_⟩
    rw [← hi, Equiv.apply_symm_apply]
  choose r hr using hex
  have hrg := geod_mirror_symm Mv hr hr'
  have hmem := hp.2 r hrg m
  have hbar : SetCorr ξ η n n' I.tm
      (if left then rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0
        else leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) 0)
      (if (!left) then rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0
        else leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) 0) := by
    cases left
    · simpa using barrier_corr_false Mv
    · simpa using barrier_corr_true Mv
  exact betweenEdges_mirror Mv.M (setCorr_range Mv.M hpp) hbar (hr m) hmem

end Mirror

/-- **Non-vacuity of `QMirrorV`.** -/
theorem ae_qMirrorV (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (x : LocalMap) (I : MirrorPlaneIso ξ (Transport.Psi ξ)),
      ballOfPlane ξ 0 = some x → ballOfPlane (Transport.Psi ξ) 0 = some x.mirror →
      (∀ (j : ℤ) (σ : Bool), TmData ξ (Transport.Psi ξ) j σ (I.tm j)) →
      (∀ (j : ℤ) (σ : Bool), TmData (Transport.Psi ξ) ξ j σ (I.tm.symm j)) →
      QMirrorV ξ (Transport.Psi ξ) (tauN ξ) (tauN (Transport.Psi ξ)) I := by
  have tr : ∀ {p : (ℤ → Step) → Prop}, (∀ᵐ η ∂W.dual.lawZ, p η) → ∀ᵐ ξ ∂W.lawZ, p (Transport.Psi ξ) :=
    fun h => ae_of_ae_map (Transport.aemeasurable_Psi W) (by rw [Transport.coup_law]; exact h)
  filter_upwards [ae_qMirror W, ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W,
    tr (ae_tauK_isSome W.dual), ae_hat_hasOut_used_tau W, tr (ae_hat_hasOut_used_tau W.dual)]
    with ξ hM hR hR' hτ hτ' hho hho' x I h1 h2 htm htm'
  obtain ⟨n, hn⟩ := hτ 1
  obtain ⟨n', hn'⟩ := hτ' 1
  have hMM := hM x I h1 h2 htm htm'
  obtain ⟨g1, g2⟩ := geo_root hR.osc hR'.osc I (by rw [hn]; rfl) (by rw [hn']; rfl)
  rw [tau1Z_eq_tauN] at g1 g2
  have key : ∀ {ζ : ℤ → Step} {k : ℕ}, PlaneReg ζ → tauK (shiftSeq ζ 0) 1 = some k →
      rightOutPlane ζ (k : ℤ) false = some (k : ℤ) := by
    intro ζ k hreg hk
    have h0 : rightOutPlane ζ 0 true = some (k : ℤ) := lemma43R_det hreg.osc hk
    have hv := tau_vtx hreg hk
    have hg := (MirrorPlaneIso.quot_eq_iff_glue ζ _ _).1 hv
    have := rightOutPlane_glue ζ hg
    rw [this]
    exact h0
  rw [tauN_of_tauK hn] at hMM g1 ⊢
  rw [tauN_of_tauK hn'] at hMM g2 ⊢
  exact ⟨hMM, (leftOutPlane_vtx g1).trans (rightOutPlane_vtx g2).symm, key hR hn, key hR' hn',
    hho 1 n hn, hho' 1 n' hn'⟩

/-- **(S2).**  The q-most geodesics of `M̂_{τ₁,∞}(ξ)` and `M̂_{τ̄₁,∞}(Ψ ξ)` correspond edge by edge. -/
theorem geodMirror (W : Weights) (xdp : XDPKind) (left : Bool) : GeodMirror W xdp left := by
  have tr : ∀ {p : (ℤ → Step) → Prop}, (∀ᵐ η ∂W.dual.lawZ, p η) → ∀ᵐ ξ ∂W.lawZ, p (Transport.Psi ξ) :=
    fun h => ae_of_ae_map (Transport.aemeasurable_Psi W) (by rw [Transport.coup_law]; exact h)
  filter_upwards [ae_qMirrorV W, ae_qGeod_hat W xdp left, tr (ae_qmost_hat_tau W.dual xdp (!left)),
    ae_tauK_isSome W, tr (ae_tauK_isSome W.dual)]
    with ξ hMv hg hu hτ hτ' x I h1 h2 htm htm'
  obtain ⟨n, hn⟩ := hτ 1
  obtain ⟨n', hn'⟩ := hτ' 1
  have Mv := hMv x I h1 h2 htm htm'
  rw [tauN_of_tauK hn, tauN_of_tauK hn'] at Mv ⊢
  obtain ⟨p, hp0, hpq, -⟩ := hg 1 n hn
  have hex : ∀ m, ∃ e', EdgeCorr ξ (Transport.Psi ξ) n n' I.tm (p m) e' := by
    intro m
    obtain ⟨i, hi⟩ := (hpq.1.2.1 m).1
    obtain ⟨i', hi'⟩ := edgeCorr_exists Mv.M i
    exact ⟨_, i, i', hi.symm, rfl, hi'⟩
  choose p' hpp using hex
  have hq' := qmost_mirror Mv hpp hpq
  refine ⟨p, p', hp0, qGeod_eq_some_of_exists_unique xdp (!left) (hu 1 n' hn' (0 : ℕ)) hq', fun m => ?_⟩
  obtain ⟨i, i', h1, h2, h3⟩ := hpp m
  refine ⟨_, by rw [h1]; exact quadTime_lamId ξ n i, ?_⟩
  rw [h2, quadTime_lamId, h3]

/-- **`SideMirror`** (S1 of `review/plans/rest-interface.md`): almost surely, the right side of `P̄^{q̄}_{x_1}` in
`M_{0,∞}(Ψ ξ)` is the mirror of the left side of the q-most geodesic `P̂` of the quadrant `M̂_{τ₁,∞}(ξ)`. -/
theorem sideMirror (W : Weights) (xdp : XDPKind) (left : Bool) : SideMirror W xdp left :=
  sideMirror_of_geodMirror W xdp left (geodMirror W xdp left)

end BipolarBusemann.Internal.Section4

end
