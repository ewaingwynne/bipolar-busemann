module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructTop

/-!
# Insertion corners: at most one per vertex, on the outer cycle (packet G-ST, parts (a) and (b))

* `IsTop.vt_inj`: the top darts of a reachable state have pairwise distinct vertices.
* `IsTop.mem_outer`: top darts lie on the outer cycle.
* `leftNb_stageN_eq_of_not_top`: the rotation of an old dart that is not a top dart of `stageN ζ n` is the same in
  every later stage `stageN ζ (n + j)`.
* `ins_isTop`, `ins_mem_outer` (b), `ins_vt_inj` (a): an *insertion corner* (an old dart whose rotation successor
  changes) is a top dart, hence an outer-cycle corner, and there is at most one per vertex.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem head_lastLR_eq_tz {T : KState} (hT : Good T) : (T.edge (lastLR T)).head = tz T := by
  have hne : T.LR ≠ [] := hT.inv.lrne
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hT.geo.ex
  have h5 := FW.head_last h4 hne
  have h6 : tz T = t2 := tz_eq_t2 hT.inv ⟨a0, h1⟩ h2
  have h7 : lastLR T = T.LR.getLast hne := by
    unfold lastLR; rw [List.getLast?_eq_getLast_of_ne_nil hne]; rfl
  rw [h7, h5, h6]

theorem IsTop.vt_inj {T : KState} (hT : Good T) {d d' : ℕ} (h : IsTop T d) (h' : IsTop T d')
    (hv : T.vt d = T.vt d') : d = d' := by
  have hw := hT.inv.wf
  have hUL := hT.UL_tails_nodup
  have hURt : (T.UR.map fun e => (T.edge e).tail).Nodup := by
    rw [hT.inv.ur_chain]
    exact hT.inv.ur_nodup.sublist (List.dropLast_sublist _)
  have hlt : ∀ e, e ∈ T.UL ∨ e ∈ T.UR → e < T.E.length := fun e he =>
    hw.lt e (by rcases he with he | he <;> simp [he])
  have hULUR : ∀ e ∈ T.UL, ∀ e' ∈ T.UR, (T.edge e).tail ≠ (T.edge e').tail := by
    intro e he e' he' heq
    have h1 : (T.edge e').tail ∈ urV T := by
      have : (T.edge e').tail ∈ (urV T).dropLast := by
        rw [← hT.inv.ur_chain]; exact List.mem_map_of_mem he'
      exact List.mem_of_mem_dropLast this
    exact hT.inv.snk_pres e (hlt e (Or.inl he)) (hw.ul e he) (heq ▸ h1)
  have hlow : ∀ e, (e ∈ T.UL ∨ e ∈ T.UR) → (T.edge e).tail ≠ (T.edge (lastLR T)).head := by
    intro e he
    rw [head_lastLR_eq_tz hT]
    exact tail_ne_tz hT (hlt e he)
  have hlast : T.vt (2 * lastLR T + 1) = (T.edge (lastLR T)).head := vt_bwd T _
  rcases h with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl <;>
    rcases h' with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ | rfl
  · rw [vt_fwd, vt_fwd] at hv
    have := List.inj_on_of_nodup_map hUL he he' hv
    rw [this]
  · rw [vt_fwd, vt_fwd] at hv
    exact absurd hv (hULUR e he e' he')
  · rw [vt_fwd, hlast] at hv
    exact absurd hv (hlow e (Or.inl he))
  · rw [vt_fwd, vt_fwd] at hv
    exact absurd hv.symm (hULUR e' he' e he)
  · rw [vt_fwd, vt_fwd] at hv
    have := List.inj_on_of_nodup_map hURt he he' hv
    rw [this]
  · rw [vt_fwd, hlast] at hv
    exact absurd hv (hlow e (Or.inr he))
  · rw [vt_fwd, hlast] at hv
    exact absurd hv.symm (hlow e' (Or.inl he'))
  · rw [vt_fwd, hlast] at hv
    exact absurd hv.symm (hlow e' (Or.inr he'))
  · rfl

theorem IsTop.mem_outer {T : KState} (hT : Good T) {d : ℕ} (h : IsTop T d) : d ∈ T.outerCycle := by
  have hlr : T.LR ≠ [] := hT.inv.lrne
  rcases h with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl
  · simp [outerCycle, he]
  · simp [outerCycle, he]
  · obtain ⟨Z, zl, hZ⟩ : ∃ Z zl, T.LR = Z ++ [zl] :=
      ⟨T.LR.dropLast, T.LR.getLast hlr, (List.dropLast_append_getLast hlr).symm⟩
    have : lastLR T = zl := by simp [lastLR, hZ]
    rw [this]
    simp [outerCycle, hZ]

theorem IsTop.lt {T : KState} (hT : Good T) {d : ℕ} (h : IsTop T d) : d < 2 * T.E.length :=
  CycPart.lt_of_cyc hT.perm (outerCycle_mem_cycles T) (IsTop.mem_outer hT h)

/-- **Agreement along a run.** An old dart that is not a top dart of `stageN ζ n` has the same rotation successor in
every later stage. -/
theorem leftNb_stageN_eq_of_not_top (ζ : ℕ → Step) (n j : ℕ) {d : ℕ}
    (hd : d < 2 * (stageN ζ n).E.length) (hnt : ¬ IsTop (stageN ζ n) d) :
    (stageN ζ (n + j)).leftNb d = (stageN ζ n).leftNb d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hS := good_stageN ζ (n + j)
    have hle := stageN_E_mono ζ (Nat.le_add_right n j)
    have hdS : d < 2 * (stageN ζ (n + j)).E.length := by omega
    have hno : d ∉ outStep (stageN ζ (n + j)) (ζ (n + j)) := fun hmem =>
      hnt (outStep_old_top hS (jinv_stageN ζ n j) _ hd hmem)
    have := leftNb_step_agree hS (ζ (n + j)) hdS hno
    rw [show n + (j + 1) = (n + j) + 1 from rfl, stageN_succ, this, ih]

/-- an *insertion corner*: an old dart whose rotation successor in the later stage differs from the earlier one -/
def InsCorner (T S : KState) (d : ℕ) : Prop := d < 2 * T.E.length ∧ S.leftNb d ≠ T.leftNb d

/-- (b) insertion corners are top darts of `T` -/
theorem ins_isTop (ζ : ℕ → Step) (n j : ℕ) {d : ℕ}
    (h : InsCorner (stageN ζ n) (stageN ζ (n + j)) d) : IsTop (stageN ζ n) d := by
  by_contra hnt
  exact h.2 (leftNb_stageN_eq_of_not_top ζ n j h.1 hnt)

/-- (b) insertion corners are outer-cycle corners of `T` -/
theorem ins_mem_outer (ζ : ℕ → Step) (n j : ℕ) {d : ℕ}
    (h : InsCorner (stageN ζ n) (stageN ζ (n + j)) d) : d ∈ (stageN ζ n).outerCycle :=
  IsTop.mem_outer (good_stageN ζ n) (ins_isTop ζ n j h)

/-- (a) at most one insertion corner per vertex -/
theorem ins_vt_inj (ζ : ℕ → Step) (n j : ℕ) {d d' : ℕ}
    (h : InsCorner (stageN ζ n) (stageN ζ (n + j)) d)
    (h' : InsCorner (stageN ζ n) (stageN ζ (n + j)) d')
    (hv : (stageN ζ (n + j)).vt d = (stageN ζ (n + j)).vt d') : d = d' := by
  have e1 := (sameStart_stageN ζ n j).vt_eq h.1
  have e2 := (sameStart_stageN ζ n j).vt_eq h'.1
  rw [e1, e2] at hv
  exact IsTop.vt_inj (good_stageN ζ n) (ins_isTop ζ n j h) (ins_isTop ζ n j h') hv

end KState

end BipolarBusemann

end
