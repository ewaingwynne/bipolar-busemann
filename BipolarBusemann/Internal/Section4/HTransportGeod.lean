module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SideMirrorGeod
public import BipolarBusemann.Internal.Section4.Lemma412Index
public import BipolarBusemann.Internal.Section4.BdDictFinal

/-!
# `HTransport`, part 1 (H1): the q-most geodesics from the vertices `y_j` are mirrored

Setting of `SideMirrorGeod` (`QMirrorV ξ η n n' I`).  The statements of `SideMirrorGeod` for the roots are
extended to corresponding vertices `a` of `M(ẑ)` and `b` of `M(ẑ')` (`hatPlaneVtx η n' b = I.vtx (hatPlaneVtx ξ n a)`).

* `used_end_iff`, `mirror_used_iff`: the vertex dictionary for used vertices.
* `geod_mirror_at`, `geod_mirror_at_symm`: infinite geodesics from `a` and `b` correspond.
* `barrier_at_true`, `barrier_at_false`: the barriers from `a` and `b` are mirrored.
* `qmost_mirror_at`: the q-most geodesic from `a` is carried to the q̄-most geodesic from `b`.
* `geodY_mirror` (H1, deterministic): the q-most geodesic from `y_k` of `M(ẑ)` is carried, edge by edge, to a
  q̄-most geodesic `p'` of `M(ẑ')` whose image in `M_{0,∞}(η)` is the q̄-most geodesic from `x_{k+1}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

section Dict

variable {ξ : ℤ → Step} {n : ℕ}

theorem used_end_iff (hc : CmpCtx ξ n) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (i : ℕ) (σ : Bool) :
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = a.1 ↔
      hatPlaneVtx ξ (n : ℤ) a =
        (Quot.mk (Glue ξ) ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ), σ) : Vtx ξ) := by
  constructor
  · intro h
    exact hatPlaneVtx_eq hc.hL hc.hR h
  · intro h
    have h2 := hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n i σ) (i := i) (σ := σ) rfl
    have h3 : a = usedEnd ξ n i σ := hatPlaneVtx_inj hc.hL hc.hR (h.trans h2.symm)
    rw [h3]
    rfl

/-- Transfer of an infinite geodesic along index sequences with matching vertices and distances. -/
theorem geod_transfer_at {X : XDPKind} {ζ ζ' : ℕ → Step} {i i' : ℕ → ℕ} {x x' : ℕ}
    (hroot : endId ζ (i 0) false = x → endId ζ' (i' 0) false = x')
    (hend : ∀ m, endId ζ (i m) true = endId ζ (i (m + 1)) false →
      endId ζ' (i' m) true = endId ζ' (i' (m + 1)) false)
    (hdist : ∀ a b, XDPKind.dist (V := HalfPlane ζ) X (endId ζ (i a) false) (endId ζ (i b) true) =
      XDPKind.dist (V := HalfPlane ζ') X (endId ζ' (i' a) false) (endId ζ' (i' b) true))
    (h : IsInfGeodesic X ζ x (fun m => lamId ζ (i m))) :
    IsInfGeodesic X ζ' x' (fun m => lamId ζ' (i' m)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun m => ⟨⟨i' m, rfl⟩, ?_⟩, fun a b hab => ?_⟩
  · simp only [edgeEnd_lamId] at h1 ⊢
    exact congrArg some (hroot (Option.some.inj h1))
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

theorem mirror_used_iff (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ)) {i i' : ℕ} (σ : Bool)
    (h1 : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) = (n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i' : ℕ)) :
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = a.1 ↔ endId (Zhat (shiftSeq η (n' : ℤ))) i' σ = b.1 := by
  rw [used_end_iff Mv.M.hc, used_end_iff Mv.M.hc', hab, ← h1]
  constructor
  · intro h
    exact congrArg I.vtx h
  · intro h
    exact I.vtx_bijective.1 h

theorem geod_mirror_at (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ)) {X : XDPKind} {r r' : ℕ → ℕ}
    (hrr : ∀ m, EdgeCorr ξ η n n' I.tm (r m) (r' m))
    (h : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 r) :
    IsInfGeodesic X (Zhat (shiftSeq η (n' : ℤ))) b.1 r' := by
  choose i i' hi hi' ht using hrr
  obtain rfl : r = fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (i m) := funext hi
  obtain rfl : r' = fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (i' m) := funext hi'
  exact geod_transfer_at (fun h0 => (mirror_used_iff Mv hab false (ht 0)).1 h0)
    (fun m hm => (mirror_end_iff Mv true false (ht m) (ht (m + 1))).1 hm)
    (fun a b => quad_dist_mirror Mv X false true (ht a) (ht b)) h

theorem geod_mirror_at_symm (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ)) {X : XDPKind} {r r' : ℕ → ℕ}
    (hrr : ∀ m, EdgeCorr ξ η n n' I.tm (r m) (r' m))
    (h : IsInfGeodesic X (Zhat (shiftSeq η (n' : ℤ))) b.1 r') :
    IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 r := by
  choose i i' hi hi' ht using hrr
  obtain rfl : r = fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (i m) := funext hi
  obtain rfl : r' = fun m => lamId (Zhat (shiftSeq η (n' : ℤ))) (i' m) := funext hi'
  exact geod_transfer_at (fun h0 => (mirror_used_iff Mv hab false (ht 0)).2 h0)
    (fun m hm => (mirror_end_iff Mv true false (ht m) (ht (m + 1))).2 hm)
    (fun a b => (quad_dist_mirror Mv X false true (ht a) (ht b)).symm) h

/-- The plane vertices of corresponding used vertices are glued after the mirror. -/
theorem mirror_used_glue (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ)) {i₀ i₀' : ℕ} {σ₀ σ₀' : Bool}
    (h₀ : endId (Zhat (shiftSeq ξ (n : ℤ))) i₀ σ₀ = a.1)
    (h₀' : endId (Zhat (shiftSeq η (n' : ℤ))) i₀' σ₀' = b.1) :
    Glue η (I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ)), σ₀)
      ((n' : ℤ) + (jdict (shiftSeq η (n' : ℤ)) i₀' : ℕ), σ₀') := by
  have e1 := (used_end_iff Mv.M.hc a i₀ σ₀).1 h₀
  have e2 := (used_end_iff Mv.M.hc' b i₀' σ₀').1 h₀'
  rw [hab, e1] at e2
  exact (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 e2

/-- The rightmost path from `a` is mirrored to the leftmost path from `b`. -/
theorem barrier_at_true (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ))
    (ha : HatReach ξ n a) (hb : HatReach η n' b) :
    SetCorr ξ η n n' I.tm (rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1)
      (leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1) := by
  obtain ⟨i₀, σ₀, h₀⟩ := a.2
  obtain ⟨i₀', σ₀', h₀'⟩ := b.2
  have hae : usedEnd ξ n i₀ σ₀ = a := Subtype.ext h₀
  have hbe : usedEnd η n' i₀' σ₀' = b := Subtype.ext h₀'
  have hR := fun m => quad_rightPath_plane Mv.M.hc Mv.rroot Mv.out m i₀ σ₀ (hae ▸ ha)
  have hL := fun m => quad_leftPath_plane Mv.M.hc' Mv.out' m i₀' σ₀' (hbe ▸ hb)
  rw [h₀] at hR
  rw [h₀'] at hL
  choose j hj1 hj2 using hR
  choose j' hj1' hj2' using hL
  have hg := mirror_used_glue Mv hab h₀ h₀'
  have hcorr : ∀ m, EdgeCorr ξ η n n' I.tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m))
      (lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m)) := by
    intro m
    refine ⟨j m, j' m, rfl, rfl, ?_⟩
    have h := I.toMirrorSel.rightPath m ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ), σ₀)
    rw [hj2 m, leftPathPlane_glue η m hg, hj2' m] at h
    exact Option.some.inj h
  have e1 : rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 =
      Set.range fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1 m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1 m⟩
  have e2 : leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1 =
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

/-- The leftmost path from `a` is mirrored to the rightmost path from `b`. -/
theorem barrier_at_false (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ))
    (ha : HatReach ξ n a) (hb : HatReach η n' b) :
    SetCorr ξ η n n' I.tm (leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1)
      (rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1) := by
  obtain ⟨i₀, σ₀, h₀⟩ := a.2
  obtain ⟨i₀', σ₀', h₀'⟩ := b.2
  have hae : usedEnd ξ n i₀ σ₀ = a := Subtype.ext h₀
  have hbe : usedEnd η n' i₀' σ₀' = b := Subtype.ext h₀'
  have hL := fun m => quad_leftPath_plane Mv.M.hc Mv.out m i₀ σ₀ (hae ▸ ha)
  have hR := fun m => quad_rightPath_plane Mv.M.hc' Mv.rroot' Mv.out' m i₀' σ₀' (hbe ▸ hb)
  rw [h₀] at hL
  rw [h₀'] at hR
  choose j hj1 hj2 using hL
  choose j' hj1' hj2' using hR
  have hg := mirror_used_glue Mv hab h₀ h₀'
  have hcorr : ∀ m, EdgeCorr ξ η n n' I.tm (lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m))
      (lamId (Zhat (shiftSeq η (n' : ℤ))) (j' m)) := by
    intro m
    refine ⟨j m, j' m, rfl, rfl, ?_⟩
    have h := I.toMirrorSel.leftPath m ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i₀ : ℕ), σ₀)
    rw [hj2 m, rightPathPlane_glue η m hg, hj2' m] at h
    exact Option.some.inj h
  have e1 : leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 =
      Set.range fun m => lamId (Zhat (shiftSeq ξ (n : ℤ))) (j m) := by
    ext e
    constructor
    · rintro ⟨m, hm⟩
      rw [hj1 m] at hm
      exact ⟨m, Option.some.inj hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, hj1 m⟩
  have e2 : rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1 =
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

/-- **The q-most geodesic from `a` is carried to the q̄-most geodesic from `b`.** -/
theorem qmost_mirror_at (Mv : QMirrorV ξ η n n' I) {a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))}
    {b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ))
    (ha : HatReach ξ n a) (hb : HatReach η n' b) {left : Bool} {X : XDPKind} {p p' : ℕ → ℕ}
    (hpp : ∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m))
    (hp : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p) :
    IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b.1 p' := by
  refine ⟨geod_mirror_at Mv hab hpp hp.1, fun r' hr' m => ?_⟩
  have hex : ∀ m, ∃ e, EdgeCorr ξ η n n' I.tm e (r' m) := by
    intro m
    obtain ⟨i', hi'⟩ := (hr'.2.1 m).1
    obtain ⟨i, hi⟩ := edgeCorr_exists Mv.M.symm i'
    refine ⟨lamId (Zhat (shiftSeq ξ (n : ℤ))) i, i, i', rfl, hi'.symm, ?_⟩
    rw [← hi, Equiv.apply_symm_apply]
  choose r hr using hex
  have hrg := geod_mirror_at_symm Mv hab hr hr'
  have hmem := hp.2 r hrg m
  have hbar : SetCorr ξ η n n' I.tm
      (if left then rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1
        else leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1)
      (if (!left) then rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1
        else leftPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1) := by
    cases left
    · simpa using barrier_at_false Mv hab ha hb
    · simpa using barrier_at_true Mv hab ha hb
  exact betweenEdges_mirror Mv.M (setCorr_range Mv.M hpp) hbar (hr m) hmem

/-- **(H1), deterministic form.** -/
theorem geodY_mirror (Mv : QMirrorV ξ η n n' I) {left : Bool} {X : XDPKind} (hE : QmEta X η n')
    (hg1 : leftOutPlane η 0 true = some (I.tm (n : ℤ))) (hg2 : rightOutPlane η 0 true = some (n' : ℤ))
    (huq : ∀ x : ℕ, ∃! p : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) x p)
    (huq' : ∀ x : ℕ, ∃! p : ℕ → ℕ, IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) x p) (k : ℕ) :
    ∃ (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))) (p p' : ℕ → ℕ),
      HatReach ξ n a ∧ HatReach η n' b ∧
      hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ) ∧
      yVtx (Zhat (shiftSeq ξ (n : ℤ))) k = some a.1 ∧
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p ∧
      qGeodY left X (Zhat (shiftSeq ξ (n : ℤ))) k = some p ∧
      (∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m)) ∧
      IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b.1 p' ∧
      xk (shiftSeq η 0) ((k : ℤ) + 1) = some (hatToHalf0 η n' b).1 ∧
      qGeod (!left) X (shiftSeq η 0) ((k : ℤ) + 1) = some (fun i => hatEdgeId η n' (p' i)) := by
  have hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true) :=
    fun i => Mv.out (usedEnd ξ n i true)
  have hout' : ∀ i, HasOut (Zhat (shiftSeq η (n' : ℤ))) (endId (Zhat (shiftSeq η (n' : ℤ))) i true) :=
    fun i => Mv.out' (usedEnd η n' i true)
  obtain ⟨a, b, m, hy, hm, hab, hbh, hxk⟩ := qm_y_x_index X I Mv.M.hc hout hE Mv.M.geo hg1 hg2 k
  have ha : HatReach ξ n a := by
    obtain ⟨a₂, t, ha₂, -, hy₂, -, -⟩ := leftBdy_plane Mv.M.hc hout k
    have : a₂ = a := Subtype.ext (Option.some.inj (hy₂.symm.trans hy))
    rw [← this]; exact ha₂
  have hrootv : I.vtx (Quot.mk (Glue ξ) ((n : ℤ), false)) = Quot.mk (Glue η) ((n' : ℤ), false) := Mv.root
  have hb : HatReach η n' b := by
    have hr := reach_mirror I ha
    rw [Mv.M.geo, hrootv] at hr
    unfold HatReach
    rw [hab]
    exact hr
  obtain ⟨p, hp, -⟩ := id (huq a.1)
  have hex : ∀ m, ∃ e', EdgeCorr ξ η n n' I.tm (p m) e' := by
    intro m
    obtain ⟨i, hi⟩ := (hp.1.2.1 m).1
    obtain ⟨i', hi'⟩ := edgeCorr_exists Mv.M i
    exact ⟨_, i, i', hi.symm, rfl, hi'⟩
  choose p' hpp using hex
  have hq' := qmost_mirror_at Mv hab ha hb hpp hp
  have hB := barrier_hat_eq Mv.M.hc' hout' (!left) b hb (Mv.out' b)
  have hex' := existsUnique_half_of_hat Mv.M.hc' (!left) X b hb hB
    (noLeak_hat_of_barrier Mv.M.hc' Mv.M.hg' (!left) X b hB) (huq' b.1)
  have hp0 := isQMost_hat_to_half_of_barrier Mv.M.hc' (!left) X b hb hB p' hq'
  have hxk' : xk (shiftSeq η 0) ((k : ℤ) + 1) = some (hatToHalf0 η n' b).1 := by rw [hbh]; exact hxk
  refine ⟨a, b, p, p', ha, hb, hab, hy, hp, ?_, hpp, hq', hxk', ?_⟩
  · unfold qGeodY
    rw [hy]
    exact qGeodFrom_eq_some_of_unique (huq a.1) hp
  · unfold qGeod
    rw [hxk']
    exact qGeodFrom_eq_some_of_unique hex' hp0

end Mirror

end BipolarBusemann.Internal.Section4

end
