module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueTop
public import BipolarBusemann.Internal.Section4.RigidHdetSetStage
public import BipolarBusemann.Internal.Section4.SliceOuterEast
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen
public import BipolarBusemann.Internal.Section4.PlaneRotHat

/-!
# `BallDet`, late stages: flags of the old edges and presence of the piece (packet BALLDET-F)

* `ur_empty_eta`: at the east times `η_k` the upper-right list is empty.
* `flags_late`: for a walk whose second coordinate is unbounded below, in every late stage `S = stageN ζ (n + j)`
  the upper-right stubs of `T = stageN ζ n` are all activated: an old edge is missing in `S` iff it is missing in
  `T` and is not a stub of `T.UR` (the flag hypothesis `hflag` of `restrPartIso_glue`, for two walks with the same
  `T`).
* `present_late`: for a set `D` of active edges, the darts of the radius-`R` reach of the restriction of a late
  stage to `D` are present (the hypothesis `hpres`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk

variable {ζ : ℕ → Step}

theorem eta_ge (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) : k ≤ eta ζ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := eta_lt_of_lt hR (show k < k + 1 by omega)
    omega

theorem ur_empty_eta (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) : (stageN ζ (eta ζ k)).UR = [] := by
  obtain ⟨h1, h2⟩ := eta_spec hR k
  have h3 := (lengths_stageN ζ (eta ζ k)).2.2
  have h4 : walkMin (fun j => (ZwalkN ζ j).2) (eta ζ k) = (ZwalkN ζ (eta ζ k)).2 := by
    apply walkMin_eq_last
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · have := h2 j h
      have e1 : Rw2 ζ j = (ZwalkN ζ j).2 := rfl
      have e2 : Rw2 ζ (eta ζ k) = (ZwalkN ζ (eta ζ k)).2 := rfl
      omega
    · rw [h]
  rw [h4, sub_self] at h3
  exact List.length_eq_zero_iff.1 (by exact_mod_cast h3)

/-- In a late stage no stub of the old stage is still on the upper-right list. -/
theorem ur_gone (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (n : ℕ) {m : ℕ} (hm : eta ζ n ≤ m) {e : ℕ}
    (he : e ∈ (stageN ζ n).UR) : e ∉ (stageN ζ m).UR := by
  intro h
  have hn := eta_ge hR n
  have hlt : e < (stageN ζ n).E.length :=
    (good_stageN ζ n).inv.wf.lt e (by simp [he])
  have hlt' : e < (stageN ζ (eta ζ n)).E.length := lt_of_lt_of_le hlt (stageN_E_mono ζ hn)
  have := (old_ul_or_ur ζ (eta ζ n) hlt' m hm).2 h
  rw [ur_empty_eta hR n] at this
  simp at this

/-- **Flags of the old edges in a late stage.** -/
theorem flags_late (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (n : ℕ) {j : ℕ} (hj : eta ζ n ≤ n + j) {e : ℕ}
    (he : e < (stageN ζ n).E.length) :
    ((stageN ζ (n + j)).E[e]?.map ERec.missing) = some true ↔
      (((stageN ζ n).edge e).missing = true ∧ e ∉ (stageN ζ n).UR) := by
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have heS : e < (stageN ζ (n + j)).E.length := by omega
  have h1 : ((stageN ζ (n + j)).E[e]?.map ERec.missing) = some ((stageN ζ (n + j)).edge e).missing := by
    rw [edge_of_lt _ heS, List.getElem?_eq_getElem heS]; rfl
  rw [h1]
  obtain ⟨k, r, hF, -⟩ := iface_stageN ζ n j
  have hr : r = (stageN ζ n).UR.length := by
    by_contra hne
    have hlt : r < (stageN ζ n).UR.length := lt_of_le_of_ne hF.hr hne
    obtain ⟨X, hX, -⟩ := hF.ur
    have hmem : (stageN ζ n).UR[r] ∈ (stageN ζ (n + j)).UR := by
      rw [hX, List.drop_eq_getElem_cons hlt]
      exact List.mem_append_right _ List.mem_cons_self
    exact ur_gone hR n hj (List.getElem_mem hlt) hmem
  have htake : (stageN ζ n).UR.take r = (stageN ζ n).UR := by rw [hr]; exact List.take_length
  by_cases heU : e ∈ (stageN ζ n).UR
  · have := (hF.fl1 e (by rw [htake]; exact heU)).2
    rw [this]
    simp [heU]
  · have := hF.fl2 e he (by rw [htake]; exact heU)
    rw [this]
    simp [heU]

/-- **The darts of the piece near the root are present in late stages.** -/
theorem present_late (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c) (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c)
    (D : Set ℕ) (hact : ∀ e ∈ D, IsActiveEdge ζ e) {e0 v0 : ℕ} (h0 : edgeEnd ζ e0 false = some v0)
    (R : ℕ) : ∃ k0, ∀ K, k0 ≤ K → ∀ d, SideReachId (stageN ζ K) D ∅ (2 * e0) R d →
      ((stageN ζ K).E[d / 2]?.map ERec.missing) ≠ some true := by
  obtain ⟨kv, hkv, hv0⟩ := root_vertex_lt h0
  obtain ⟨k1, hk1⟩ := bvf_frozen hL hR D hv0 R
  refine ⟨max k1 kv, fun K hK d hd => ?_⟩
  obtain ⟨N, A, Ks, x, hx, rfl⟩ := hd
  have he : e0 < (stageN ζ K).E.length :=
    lt_of_lt_of_le hkv (stageN_E_mono ζ (le_trans (le_max_right _ _) hK))
  have hb := ksub_reach_bvf Ks (vt_root_of_edgeEnd h0 he) R x hx
  have hfz := hk1 _ hb
  have hp := frozen_active_present ζ (le_trans (le_max_left _ _) hK) hfz (Ks.e x).2.1 rfl
    (hact _ (Ks.e x).2.2)
  have hlt : (Ks.e x).1 / 2 < (stageN ζ K).E.length := by have := (Ks.e x).2.1; omega
  rw [List.getElem?_eq_getElem hlt]
  rw [edge_of_lt _ hlt] at hp
  simp [hp]

end BipolarBusemann.Internal.Section4

end
