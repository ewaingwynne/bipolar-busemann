module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaGlue
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen

/-!
# `h2`: the reach of a restriction is the same in all late stages (packet BALLDET-F, round 4)

* `restrPartIso_id_of_frozen`: if the vertices at distance `≤ J` from the root in the restriction to `D` are frozen
  at a stage `k0 ≤ k ≤ k'`, the identity of dart ids is a `RestrPartIso` of radius `J` between the restrictions of
  the stages `k` and `k'` (the rotation and the flags at frozen vertices do not change).
* `sideReachId_stage_iff`: hence the radius-`j` reach, `j ≤ J`, as a set of dart ids, is the same at the stages `k`
  and `k'`.

This is the stabilisation needed to choose the radius of the pieces after the walks (the bookkeeping of the
pointwise gluing).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk

variable {ζ : ℕ → Step}

/-- the rotation iterates at a frozen vertex do not change -/
theorem rotIter_frozen {k k' d : ℕ} (hk : k ≤ k') (hd : d < 2 * (stageN ζ k).E.length)
    (hfz : p41Fz (stageN ζ k) ((stageN ζ k).vt d)) :
    ∀ i, (stageN ζ k').rotIter? i d = (stageN ζ k).rotIter? i d := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨z, hz⟩ : ∃ z, (stageN ζ k).rotIter? i d = some z :=
      ⟨_, rotIter_eq_pow_bh3 (good_stageN ζ k) i ⟨d, hd⟩⟩
    obtain ⟨hzl, hzv⟩ := rotIter_vt (good_stageN ζ k) i d hd z hz
    show ((stageN ζ k').rotIter? i d).bind _ = ((stageN ζ k).rotIter? i d).bind _
    rw [ih, hz]
    simp only [Option.bind_some]
    exact p41_leftNb_stageN ζ hk hzl (hzv ▸ hfz)

/-- **The identity is a partial isomorphism between late stages.** -/
theorem restrPartIso_id_of_frozen {D X : Set ℕ} {e0 v0 J k0 k k' : ℕ} (hk0 : k0 ≤ k) (hk : k ≤ k')
    (hfz : ∀ v, BVf ζ D v0 J v → p41Fz (stageN ζ k0) v) (h0 : edgeEnd ζ e0 false = some v0)
    (he0 : e0 < (stageN ζ k).E.length) (he0D : e0 ∈ D) :
    RestrPartIso J (stageN ζ k) (stageN ζ k') D X D X (2 * e0) (2 * e0) id := by
  have hmono := stageN_E_mono ζ hk
  have hr0 : 2 * e0 < 2 * (stageN ζ k).E.length ∧ 2 * e0 / 2 ∈ D :=
    ⟨by omega, by rw [show 2 * e0 / 2 = e0 by omega]; exact he0D⟩
  have hr0' : 2 * e0 < 2 * (stageN ζ k').E.length ∧ 2 * e0 / 2 ∈ D := ⟨by omega, hr0.2⟩
  obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (good_stageN ζ k) D X hr0
  obtain ⟨N', A', ⟨K'⟩⟩ := p41_exists_ksub (good_stageN ζ k') D X hr0'
  have hroot := vt_root_of_edgeEnd h0 he0
  have hfzx : ∀ x ∈ A.Reach J, p41Fz (stageN ζ k) ((stageN ζ k).vt (K.e x).1) := fun x hx =>
    p41_fz_stageN ζ hk0 (hfz _ (ksub_reach_bvf K hroot J x hx))
  refine restrPartIso_of_dartMap_weak K K' J id ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · intro x _
    exact ⟨by have := (K.e x).2.1; simp only [id]; omega, (K.e x).2.2⟩
  · intro x _ y _ h
    exact K.e.injective (Subtype.ext h)
  · intro x hx
    obtain ⟨m, hm, hr, hlt, hD, hmin⟩ := K.stageNext x
    have hit := rotIter_frozen hk (K.e x).2.1 (hfzx x hx)
    refine ⟨m, hm, by simp only [id]; rw [hit, hr], by simp only [id]; omega, hD, ?_⟩
    intro i hi him z hz hzD
    simp only [id] at hz
    rw [hit] at hz
    have hzl := (rotIter_vt (good_stageN ζ k) i _ (K.e x).2.1 z hz).1
    exact hmin i hi him z hz ⟨hzl, hzD.2⟩
  · intro x _; rfl
  · intro x _ _; rfl
  · intro x hx
    simp only [id]
    have hd := (K.e x).2.1
    have hd2 : (K.e x).1 < 2 * (stageN ζ k').E.length := by omega
    have hlt : (K.e x).1 / 2 < (stageN ζ k).E.length := by omega
    have hflag : ((stageN ζ k').edge ((K.e x).1 / 2)).missing =
        ((stageN ζ k).edge ((K.e x).1 / 2)).missing := by
      rcases hx with hx | ⟨y, hy, rfl⟩
      · refine p41_flag_stageN ζ hk (hfzx x hx) hlt ?_
        unfold p41End KState.vt
        by_cases h : (K.e x).1 % 2 = 0
        · left; simp [h]
        · right; simp [h]
      · have hdiv : (K.e (A.edgeInv y)).1 / 2 = (K.e y).1 / 2 := by rw [K.edgeInv, xor1_div]
        rw [hdiv]
        refine p41_flag_stageN ζ hk (hfzx y hy) (by have := (K.e y).2.1; omega) ?_
        unfold p41End KState.vt
        by_cases h : (K.e y).1 % 2 = 0
        · left; simp [h]
        · right; simp [h]
    rw [edge_missing_iff hd2, edge_missing_iff hd, hflag]

/-- **The reach is the same in all late stages.** -/
theorem sideReachId_stage_iff {D X : Set ℕ} {e0 v0 J k0 k k' : ℕ} (hk0 : k0 ≤ k) (hk : k ≤ k')
    (hfz : ∀ v, BVf ζ D v0 J v → p41Fz (stageN ζ k0) v) (h0 : edgeEnd ζ e0 false = some v0)
    (he0 : e0 < (stageN ζ k).E.length) (he0D : e0 ∈ D) {j : ℕ} (hj : j ≤ J) (d : ℕ) :
    SideReachId (stageN ζ k) D X (2 * e0) j d ↔ SideReachId (stageN ζ k') D X (2 * e0) j d := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := restrPartIso_id_of_frozen (X := X) hk0 hk hfz h0 he0 he0D
  have hreach := hι.reach_image j hj
  rw [sideReachId_iff K j d, sideReachId_iff K' j d]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ι x, by rw [hreach]; exact ⟨x, hx, rfl⟩, ?_⟩
    exact hfι x (Or.inl (Reach_mono A hj hx))
  · rintro ⟨x', hx', rfl⟩
    rw [hreach] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    exact ⟨x, hx, (hfι x (Or.inl (Reach_mono A hj hx))).symm⟩

end BipolarBusemann.Internal.Section4

end
