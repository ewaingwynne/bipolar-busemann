module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneSubMain
public import BipolarBusemann.Internal.Section4.MirrorClassLabel

/-!
# Stability and degenerate cases of `planeSubBall` (packet T3b)

* `planeSubBall_spec`: unfolding `planeSubBall = some x`;
* `planeSubBall_eq_none`: if the root time is not in the edge set, there is no limit;
* `planeSub_exists_ksub`, `planeSub_hcls`: the restriction of a stage exists and has a stage-independent ball
  beyond an interior stage (a re-statement, for later reuse, of the inline argument of `planeSubBall_exists`);
* `planeSub_class_stable`: for `planeSubBall ξ E X root = some x`, the radius-`r` ball class of the restriction
  of every stage `m_{a,a+k}` with `a` very negative and `a + k` very positive is `x.1 r`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

theorem planeSubBall_spec {ξ : ℤ → Step} {E X : Set ℤ} {root : ℤ} {x : LocalMap}
    (hx : planeSubBall ξ E X root = some x) (r : ℕ) :
    ∀ᶠ a in Filter.atBot, ∀ᶠ k in Filter.atTop,
      IsBallAtSub r (stage ξ a k) (planeSubSet ξ a k E) (planeSubSet ξ a k X)
        (2 * lamId (shiftSeq ξ a) (root - a).toNat) (x.1 r) := by
  unfold planeSubBall localOfRel at hx
  split_ifs at hx with h
  have := Option.some.inj hx
  rw [← this]
  exact h.choose_spec.1 r

theorem planeSubBall_eq_none {ξ : ℤ → Step} {E X : Set ℤ} {root : ℤ} (hroot : root ∉ E) :
    planeSubBall ξ E X root = none := by
  unfold planeSubBall localOfRel
  rw [dif_neg]
  rintro ⟨y, hy, -⟩
  obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot root).and (hy 0)).exists
  obtain ⟨k, hk1, hk2⟩ := (hk.and (Filter.eventually_ge_atTop (root - a).toNat)).exists
  obtain ⟨N, A, ⟨K⟩, -⟩ := hk1
  have hD := (K.e A.root).2.2
  rw [K.root, Nat.mul_div_cancel_left _ (by norm_num)] at hD
  obtain ⟨t, ht, he⟩ := hD
  rw [planeEdgeTime_lamId ξ a hk2] at he
  have : t = root := by have := Option.some.inj he; omega
  exact hroot (this ▸ ht)

theorem planeSub_exists_ksub (ξ : ℤ → Step) (E X : Set ℤ) {root : ℤ} (hroot : root ∈ E) {a : ℤ} {k : ℕ}
    (ha : a ≤ root) (hk : root ≤ a + k) :
    ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stage ξ a k) (planeSubSet ξ a k E) (planeSubSet ξ a k X)
      (2 * lamId (shiftSeq ξ a) (root - a).toNat) A) := by
  have ht : (root - a).toNat ≤ k := by omega
  refine p41_exists_ksub (good_stage ξ a k) (planeSubSet ξ a k E) (planeSubSet ξ a k X) ⟨?_, ?_⟩
  · have := lamId_lt_ext (shiftSeq ξ a) ht
    change 2 * lamId (shiftSeq ξ a) (root - a).toNat < 2 * (stageN (shiftSeq ξ a) k).E.length
    omega
  · change 2 * lamId (shiftSeq ξ a) (root - a).toNat / 2 ∈ planeSubSet ξ a k E
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    refine ⟨root, hroot, ?_⟩
    rw [planeEdgeTime_lamId ξ a ht]
    congr 1
    omega

theorem planeSub_hcls {ξ : ℤ → Step} (E X : Set ℤ) {root : ℤ} {r : ℕ} {a0 : ℤ} {k0 : ℕ}
    (hG : GSat ξ root r a0 k0) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'} {a' : ℤ} {k' : ℕ}
    (K : KSub (stage ξ a0 k0) (planeSubSet ξ a0 k0 E) (planeSubSet ξ a0 k0 X)
      (2 * lamId (shiftSeq ξ a0) (root - a0).toNat) A)
    (ha : a' ≤ a0) (hk : a0 + k0 ≤ a' + k')
    (K' : KSub (stage ξ a' k') (planeSubSet ξ a' k' E) (planeSubSet ξ a' k' X)
      (2 * lamId (shiftSeq ξ a') (root - a').toNat) A') :
    ballCls A' r = ballCls A r := by
  obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end ξ ha hk
  obtain ⟨ht, hra', hGS⟩ := hG
  have hr0 : 2 * lamId (shiftSeq ξ a0) (root - a0).toNat < 2 * (stage ξ a0 k0).E.length := by
    have := lamId_lt_ext (shiftSeq ξ a0) ht
    change 2 * lamId (shiftSeq ξ a0) (root - a0).toNat < 2 * (stageN (shiftSeq ξ a0) k0).E.length
    omega
  refine ballCls_ksub_eq_of_loc (good_stage ξ a0 k0) (good_stage ξ a' k') hL hinj K K' ?_ r
    ?_ ?_ ?_
  · change 2 * lamId (shiftSeq ξ a') (root - a').toNat = pD π (2 * lamId (shiftSeq ξ a0) (root - a0).toNat)
    rw [pD_fwd, hlam _ ht]
    congr 2
    omega
  · intro x hx
    exact hGS _ (ksub_reach_sub_kRF (good_stage ξ a0 k0) K hr0 r x hx)
  · intro e he hp
    unfold planeSubSet
    simp only [Set.mem_setOf_eq]
    rw [planeEdgeTime_embed ξ ha hk hlam he hp]
  · intro e he hp
    unfold planeSubSet
    simp only [Set.mem_setOf_eq]
    rw [planeEdgeTime_embed ξ ha hk hlam he hp]

theorem planeSub_class_stable {ξ : ℤ → Step} (hV : VertexExh ξ) {E X : Set ℤ} {root : ℤ}
    (hroot : root ∈ E) {x : LocalMap} (hx : planeSubBall ξ E X root = some x) (r : ℕ) :
    ∃ A B : ℤ, A ≤ root ∧ ∀ (a : ℤ) (k : ℕ), a ≤ A → B ≤ a + k → ∀ (N : ℕ) (A' : RFMap N),
      KSub (stage ξ a k) (planeSubSet ξ a k E) (planeSubSet ξ a k X)
        (2 * lamId (shiftSeq ξ a) (root - a).toNat) A' → ballCls A' r = x.1 r := by
  obtain ⟨a0, k0, hG⟩ := exists_gsat hV root r
  have hra : a0 ≤ root := hG.2.1
  have hrk : root ≤ a0 + k0 := by have := hG.1; omega
  obtain ⟨N0, A0, ⟨K0⟩⟩ := planeSub_exists_ksub ξ E X hroot hra hrk
  have hxr : x.1 r = ballCls A0 r := by
    obtain ⟨a', ha', hk⟩ := ((Filter.eventually_le_atBot a0).and (planeSubBall_spec hx r)).exists
    obtain ⟨k', hk1, hk2⟩ := (hk.and (Filter.eventually_ge_atTop ((a0 + k0 - a').toNat))).exists
    obtain ⟨N1, A1, ⟨K1⟩, e1⟩ := hk1
    rw [← e1]
    exact planeSub_hcls E X hG K0 ha' (by omega) K1
  refine ⟨a0, a0 + k0, hra, fun a k ha hk N A' K' => ?_⟩
  rw [hxr]
  exact planeSub_hcls E X hG K0 ha (by omega) K'

end BipolarBusemann.Internal.Section4

end
