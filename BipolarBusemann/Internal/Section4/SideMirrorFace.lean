module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareFace
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.BallDetH2Stub

/-!
# `SideMirror`, the face dictionary between the quadrant `M̂_{n,∞}` and the plane

Setting: `ξ : ℤ → Step`, `n : ℕ`, `ẑ = Zhat (shiftSeq ξ n)`; the edge `λ̂_i` of `M(ẑ)` has plane time
`n + jdict i`, and so has the face created with it.

Plane faces:
* `half_face_of_plane`: a plane face created after time `a` is a face of `M_{a,∞}`;
* `plane_face_step`: a face time is the time of a face step; `plane_face_self`: the edge created with a face has
  that face on its right; `plane_left_lt`: an edge with the face `k` on its left is older than `k`.

Quadrant faces:
* `quad_face_plane`: a face of `M(ẑ)` on a side of `λ̂_i` is the plane face on the same side;
* `quad_face_self`: a plane face whose time is `n + jdict j`, `j ≥ 1`, is a face of `M(ẑ)` (on the right of
  `λ̂_j`);
* `quad_face_full`: **every** plane edge with a face of `M(ẑ)` on a side is an edge of `M(ẑ)` with that face on the
  same side (the counting argument of `bdLeak_face_image`, for all plane times).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

variable {ξ : ℤ → Step}

/-- A plane face created after time `a`, on a side of an edge of time `≥ a`, is a face of `M_{a,∞}`. -/
theorem half_face_of_plane {a t k : ℤ} {s : Bool} (hat : a ≤ t) (hak : a < k)
    (h : faceSidePlane ξ t s = some k) :
    faceSideHalf (shiftSeq ξ a) (lamId (shiftSeq ξ a) (t - a).toNat) s =
      some (lamId (shiftSeq ξ a) (k - a).toNat) := by
  refine (side_dict ξ a (t - a).toNat s).2 ⟨k, hak, ?_, rfl⟩
  have : a + ((t - a).toNat : ℤ) = t := by omega
  rw [this]; exact h

/-- The creation of a plane face, seen in a half-plane map. -/
theorem plane_face_origin {t k : ℤ} {s : Bool} (h : faceSidePlane ξ t s = some k) :
    ∃ (a : ℤ) (t0 x y : ℕ), a ≤ t ∧ a < k ∧ shiftSeq ξ a t0 = Step.face x y ∧ (k - a).toNat = t0 + 1 ∧
      (if s then lamId (shiftSeq ξ a) (t - a).toNat ∈ (newFace (stageN (shiftSeq ξ a) t0) x y).2
        else lamId (shiftSeq ξ a) (t - a).toNat ∈ (newFace (stageN (shiftSeq ξ a) t0) x y).1) := by
  have hat : min t k - 1 ≤ t := by omega
  have hak : min t k - 1 < k := by omega
  obtain ⟨t0, x, y, hz, hF, hmem⟩ := faceSide_origin _ (half_face_of_plane hat hak h)
  exact ⟨min t k - 1, t0, x, y, hat, hak, hz, KState.lamId_inj _ hF, hmem⟩

/-- A face time is the time of a face step. -/
theorem plane_face_step {t k : ℤ} {s : Bool} (h : faceSidePlane ξ t s = some k) :
    ∃ x y, ξ k = Step.face x y := by
  obtain ⟨a, t0, x, y, -, hak, hz, hk, -⟩ := plane_face_origin h
  refine ⟨x, y, ?_⟩
  have : ξ (a + (t0 : ℤ) + 1) = Step.face x y := hz
  have e : a + (t0 : ℤ) + 1 = k := by omega
  rwa [e] at this

/-- The edge created with a face has that face on its right. -/
theorem plane_face_self {t k : ℤ} {s : Bool} (h : faceSidePlane ξ t s = some k) :
    faceSidePlane ξ k true = some k := by
  obtain ⟨a, t0, x, y, -, hak, hz, hk, -⟩ := plane_face_origin h
  have h1 : faceSideHalf (shiftSeq ξ a) (lamId (shiftSeq ξ a) (t0 + 1)) true =
      some (lamId (shiftSeq ξ a) (t0 + 1)) := by
    refine faceSide_newFace _ hz ?_
    simp only [ite_true]
    rw [lamId_face hz]
    simp [newFace]
  obtain ⟨J, haJ, hJ, hl⟩ := (side_dict ξ a (t0 + 1) true).1 h1
  have h2 := KState.lamId_inj _ hl
  have e1 : a + ((t0 + 1 : ℕ) : ℤ) = k := by omega
  have e2 : J = k := by omega
  rw [e1, e2] at hJ
  exact hJ

/-- An edge with the face `k` on its left is older than `k`. -/
theorem plane_left_lt {t k : ℤ} (h : faceSidePlane ξ t false = some k) : t < k := by
  obtain ⟨a, t0, x, y, hat, hak, hz, hk, hmem⟩ := plane_face_origin h
  simp only [Bool.false_eq_true, ite_false] at hmem
  rcases newFace_left hmem with hul | ⟨h1, h2⟩
  · have hwf := (good_stageN (shiftSeq ξ a) t0).inv.wf
    have hm : lamId (shiftSeq ξ a) (t - a).toNat ∈ (stageN (shiftSeq ξ a) t0).UL := List.mem_of_mem_drop hul
    obtain ⟨i, hi, hie⟩ := present_is_lam (shiftSeq ξ a) t0 _ (hwf.ul_lt _ hm) (hwf.ul _ hm)
    have := KState.lamId_inj _ hie
    omega
  · exact absurd ⟨_, rfl⟩ (ll_stub_not_active (shiftSeq ξ a) hz h1 h2)

variable {n : ℕ}

/-- **The faces of `M(ẑ)` are plane faces.** -/
theorem quad_face_plane (hc : CmpCtx ξ n) {i F : ℕ} {s : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) s = some F) :
    ∃ j, F = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧ 1 ≤ j ∧
      faceSidePlane ξ ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ)) s =
        some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) := by
  obtain ⟨j, rfl, h1⟩ := faceSide_hat_to_prime hc h
  obtain ⟨t, x, y, -, hF, -⟩ := faceSide_origin _ h
  have hj : j = t + 1 := KState.lamId_inj _ hF
  obtain ⟨J, hJ, hp, hl⟩ := (side_dict ξ (n : ℤ) _ s).1 h1
  have h2 := KState.lamId_inj _ hl
  refine ⟨j, rfl, by omega, ?_⟩
  rw [hp]
  congr 1
  omega

/-- **A plane face created with an edge `λ̂_j`, `j ≥ 1`, of `M(ẑ)` is a face of `M(ẑ)`.** -/
theorem quad_face_self {t : ℤ} {s : Bool} {j : ℕ} (hj : 1 ≤ j)
    (h : faceSidePlane ξ t s = some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))) :
    faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) true =
      some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) := by
  obtain ⟨x, y, hxy⟩ := plane_face_step h
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
  have jd : jdict (shiftSeq ξ (n : ℤ)) (j0 + 1) = ph (shiftSeq ξ (n : ℤ)) j0 + 1 := by simp [jdict]
  have hz : Zhat (shiftSeq ξ (n : ℤ)) j0 = Step.face x y := by
    show ξ ((n : ℤ) + (ph (shiftSeq ξ (n : ℤ)) j0 : ℕ) + 1) = _
    rw [← hxy, jd]
    congr 1
  refine faceSide_newFace _ hz ?_
  simp only [ite_true]
  rw [lamId_face hz]
  simp [newFace]

/-- The index `jdict i` of the edge id `λ̂_i` of `M(ẑ)` (junk off the active edges). -/
def quadIdx (ζ : ℕ → Step) (e : ℕ) : ℕ :=
  open Classical in if h : ∃ i, lamId (Zhat ζ) i = e then jdict ζ h.choose else 0

theorem quadIdx_lam (ζ : ℕ → Step) (i : ℕ) : quadIdx ζ (lamId (Zhat ζ) i) = jdict ζ i := by
  have h : ∃ i', lamId (Zhat ζ) i' = lamId (Zhat ζ) i := ⟨i, rfl⟩
  have hc := KState.lamId_inj _ h.choose_spec
  unfold quadIdx
  simp only [h, ↓reduceDIte, hc]

/-- **Every plane edge on the boundary of a face of `M(ẑ)` is an edge of `M(ẑ)`, with the face on the same
side.** -/
theorem quad_face_full (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {e₀ j : ℕ} {σ₀ : Bool}
    (h0 : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₀ σ₀ = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j))
    {u : ℤ} {s : Bool}
    (h : faceSidePlane ξ u s = some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ))) :
    ∃ i, u = (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℕ) ∧
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) s =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) := by
  obtain ⟨t, x, y, hz, hF, -⟩ := faceSide_origin _ h0
  have hj : j = t + 1 := KState.lamId_inj _ hF
  subst hj
  have jd : jdict (shiftSeq ξ (n : ℤ)) (t + 1) = ph (shiftSeq ξ (n : ℤ)) t + 1 := by simp [jdict]
  obtain ⟨a, hau, ha0⟩ : ∃ a : ℤ, a ≤ u ∧ a ≤ 0 := ⟨min u 0, min_le_left _ _, min_le_right _ _⟩
  have hk : a < (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) (t + 1) : ℕ) := by omega
  have hu := half_face_of_plane hau hk h
  obtain ⟨ta, xa, ya, hza, hFa, hmema⟩ := faceSide_origin _ hu
  have hta := KState.lamId_inj _ hFa
  have hstep : shiftSeq ξ a ta = Zhat (shiftSeq ξ (n : ℤ)) t := by
    show ξ (a + (ta : ℤ) + 1) = ξ ((n : ℤ) + (ph (shiftSeq ξ (n : ℤ)) t : ℕ) + 1)
    congr 1
    omega
  have hza' : shiftSeq ξ a ta = Step.face x y := hstep.trans hz
  rw [hza'] at hza
  obtain ⟨rfl, rfl⟩ := Step.face.inj hza
  set φ : ℕ → ℕ := fun e =>
    lamId (shiftSeq ξ a) ((n : ℤ) + (quadIdx (shiftSeq ξ (n : ℤ)) e : ℕ) - a).toNat with hφ
  have hact : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) (t + 1)) :=
    fun e he => faceSide_newFace _ hz (mem_bdSideList.mp he)
  have hA : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e := fun e he => bdLeak_quad_active hg (hact e he)
  have himg : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      φ e ∈ bdSideList (newFace (stageN (shiftSeq ξ a) ta) x y) s := by
    intro e he
    obtain ⟨i, rfl⟩ := hA e he
    obtain ⟨j, hj, -, hp⟩ := quad_face_plane hc (hact _ he)
    have hj' := KState.lamId_inj _ hj
    subst hj'
    have h1 := half_face_of_plane (a := a) (by omega) hk hp
    obtain ⟨t₁, x₁, y₁, hz₁, hF₁, hmem₁⟩ := faceSide_origin _ h1
    have ht₁ : t₁ = ta := by
      have h2 := KState.lamId_inj _ hF₁
      omega
    subst ht₁
    rw [hza'] at hz₁
    obtain ⟨rfl, rfl⟩ := Step.face.inj hz₁
    simp only [hφ, quadIdx_lam]
    exact mem_bdSideList.mpr hmem₁
  have hnd : ((bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map φ).Nodup := by
    refine List.Nodup.map_on (fun e he e' he' hab => ?_) (bdSideList_newFace_nodup hz s)
    obtain ⟨i, rfl⟩ := hA e he
    obtain ⟨i', rfl⟩ := hA e' he'
    simp only [hφ, quadIdx_lam] at hab
    have h2 := KState.lamId_inj _ hab
    have h3 : jdict (shiftSeq ξ (n : ℤ)) i = jdict (shiftSeq ξ (n : ℤ)) i' := by omega
    rw [canon_jdict_inj hc.hL hc.hR h3]
  have hlen : (bdSideList (newFace (stageN (shiftSeq ξ a) ta) x y) s).length ≤
      ((bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map φ).length := by
    rw [List.length_map, bdSideList_newFace_length (KState.good_stageN _ _).inv.wf.ne,
      bdSideList_newFace_length (KState.good_stageN _ _).inv.wf.ne]
  have hsub : (bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map φ ⊆
      bdSideList (newFace (stageN (shiftSeq ξ a) ta) x y) s := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact himg b hb
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le hlen
  have hmem : lamId (shiftSeq ξ a) (u - a).toNat ∈
      (bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map φ :=
    hperm.symm.subset (mem_bdSideList.mpr hmema)
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  obtain ⟨i, rfl⟩ := hA e he
  simp only [hφ, quadIdx_lam] at heq
  have h2 := KState.lamId_inj _ heq
  exact ⟨i, by omega, hact _ he⟩

end BipolarBusemann.Internal.Section4

end
