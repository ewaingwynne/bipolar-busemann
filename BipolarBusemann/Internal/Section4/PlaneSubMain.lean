module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneSubExists

/-!
# Plane sub-maps: existence of the ball limit (packet BH2), main statement

`planeSubBall_exists`: on `VertexExh ξ`, `planeSubBall ξ E X root` is defined for every edge set `E` of times
containing the root and every flag set `X`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

theorem planeSubBall_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (E X : Set ℤ) {root : ℤ}
    (hroot : root ∈ E) : ∃ x : LocalMap, planeSubBall ξ E X root = some x := by
  classical
  set Dset : ℤ → ℕ → Set ℕ := fun a k => {e | ∃ t ∈ E, planeEdgeTime ξ a k e = some t} with hDset
  set Xset : ℤ → ℕ → Set ℕ := fun a k => {e | ∃ t ∈ X, planeEdgeTime ξ a k e = some t} with hXset
  set R0 : ℤ → ℕ := fun a => 2 * lamId (shiftSeq ξ a) (root - a).toNat with hR0
  -- the restriction exists once the root is present
  have hex : ∀ (a : ℤ) (k : ℕ), a ≤ root → root ≤ a + k →
      ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stage ξ a k) (Dset a k) (Xset a k) (R0 a) A) := by
    intro a k ha hk
    have ht : (root - a).toNat ≤ k := by omega
    refine p41_exists_ksub (good_stage ξ a k) (Dset a k) (Xset a k) ⟨?_, ?_⟩
    · have := lamId_lt_ext (shiftSeq ξ a) ht
      change 2 * lamId (shiftSeq ξ a) (root - a).toNat < 2 * (stageN (shiftSeq ξ a) k).E.length
      omega
    · change 2 * lamId (shiftSeq ξ a) (root - a).toNat / 2 ∈ Dset a k
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      refine ⟨root, hroot, ?_⟩
      rw [planeEdgeTime_lamId ξ a ht]
      congr 1
      omega
  choose a k hG using exists_gsat hV root
  have hra : ∀ r, a r ≤ root := fun r => (hG r).2.1
  have hrk : ∀ r, root ≤ a r + k r := fun r => by have := (hG r).1; omega
  choose N A hK using fun r => hex (a r) (k r) (hra r) (hrk r)
  have hcls : ∀ (r : ℕ) (a' : ℤ) (k' : ℕ), a' ≤ a r → a r + k r ≤ a' + k' → ∀ (N' : ℕ) (A' : RFMap N'),
      KSub (stage ξ a' k') (Dset a' k') (Xset a' k') (R0 a') A' → ballCls A' r = ballCls (A r) r := by
    intro r a' k' ha hk N' A' K'
    obtain ⟨K⟩ := hK r
    obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end ξ ha hk
    obtain ⟨ht, hra', hGS⟩ := hG r
    have hr0 : R0 (a r) < 2 * (stage ξ (a r) (k r)).E.length := by
      have := lamId_lt_ext (shiftSeq ξ (a r)) ht
      change 2 * lamId (shiftSeq ξ (a r)) (root - a r).toNat < 2 * (stageN (shiftSeq ξ (a r)) (k r)).E.length
      omega
    refine ballCls_ksub_eq_of_loc (good_stage ξ (a r) (k r)) (good_stage ξ a' k') hL hinj K K' ?_ r
      ?_ ?_ ?_
    · change 2 * lamId (shiftSeq ξ a') (root - a').toNat = pD π (2 * lamId (shiftSeq ξ (a r)) (root - a r).toNat)
      rw [pD_fwd, hlam _ ht]
      congr 2
      omega
    · intro x hx
      exact hGS _ (ksub_reach_sub_kRF (good_stage ξ (a r) (k r)) K hr0 r x hx)
    · intro e he hp
      simp only [hDset, Set.mem_ofPred_eq]
      rw [planeEdgeTime_embed ξ ha hk hlam he hp]
    · intro e he hp
      simp only [hXset, Set.mem_ofPred_eq]
      rw [planeEdgeTime_embed ξ ha hk hlam he hp]
  let c : ℕ → BallClass := fun r => ballCls (A r) r
  have hev : ∀ r, ∀ᶠ a' in Filter.atBot, ∀ᶠ k' in Filter.atTop,
      IsBallAtSub r (stage ξ a' k') (Dset a' k') (Xset a' k') (R0 a') (c r) := by
    intro r
    filter_upwards [Filter.eventually_le_atBot (a r)] with a' ha'
    filter_upwards [Filter.eventually_ge_atTop ((a r + k r - a').toNat)] with k' hk'
    obtain ⟨N', A', ⟨K'⟩⟩ := hex a' k' (by have := hra r; omega) (by have := hrk r; omega)
    exact ⟨N', A', ⟨K'⟩, hcls r a' k' ha' (by omega) N' A' K'⟩
  have hrel : ∀ r, RestrictRel r (c r) (c (r + 1)) := by
    intro r
    set a' : ℤ := min (a r) (a (r + 1)) with ha'
    set k' : ℕ := (max (a r + k r) (a (r + 1) + k (r + 1)) - a').toNat with hk'
    have h1 : a' ≤ a r := min_le_left _ _
    have h2 : a' ≤ a (r + 1) := min_le_right _ _
    have h3 : a r + k r ≤ a' + k' := by
      have := le_max_left (a r + k r) (a (r + 1) + k (r + 1)); omega
    have h4 : a (r + 1) + k (r + 1) ≤ a' + k' := by
      have := le_max_right (a r + k r) (a (r + 1) + k (r + 1)); omega
    obtain ⟨N', A', ⟨K'⟩⟩ := hex a' k' (by have := hra r; omega) (by have := hrk r; omega)
    exact ⟨Fin N', inferInstance, inferInstance, A', hcls r a' k' h1 h3 N' A' K',
      hcls (r + 1) a' k' h2 h4 N' A' K'⟩
  let x : LocalMap := ⟨c, hrel⟩
  have hx : ∀ r, (∀ᶠ a' in Filter.atBot, ∀ᶠ k' in Filter.atTop,
      IsBallAtSub r (stage ξ a' k') (Dset a' k') (Xset a' k') (R0 a') (x.1 r)) := hev
  have huniq : ∀ y : LocalMap, (∀ r, (∀ᶠ a' in Filter.atBot, ∀ᶠ k' in Filter.atTop,
      IsBallAtSub r (stage ξ a' k') (Dset a' k') (Xset a' k') (R0 a') (y.1 r))) → y = x := by
    intro y hy
    apply Subtype.ext
    funext r
    obtain ⟨a', ha', hk⟩ := ((Filter.eventually_le_atBot (a r)).and (hy r)).exists
    obtain ⟨k', hk1, hk2⟩ := ((hk).and (Filter.eventually_ge_atTop ((a r + k r - a').toNat))).exists
    obtain ⟨N1, A1, ⟨K1⟩, e1⟩ := hk1
    rw [← e1]
    exact hcls r a' k' ha' (by omega) N1 A1 K1
  have hex1 : ∃! y : LocalMap, ∀ r, (∀ᶠ a' in Filter.atBot, ∀ᶠ k' in Filter.atTop,
      IsBallAtSub r (stage ξ a' k') (Dset a' k') (Xset a' k') (R0 a') (y.1 r)) :=
    ⟨x, hx, huniq⟩
  refine ⟨x, ?_⟩
  unfold planeSubBall localOfRel
  rw [dif_pos hex1]
  congr 1
  exact hex1.unique hex1.choose_spec.1 hx

end BipolarBusemann.Internal.Section4

end
