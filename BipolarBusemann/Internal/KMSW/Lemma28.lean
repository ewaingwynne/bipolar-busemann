module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Stage

/-!
# KMSW procedure: Lemma 2.8 (list level and for the stage `m_{s,t}`)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem step_edge_old (s : KState) (t : Step) {f : ℕ} (hf : f < s.E.length) :
    ((s.step t).edge f).tail = (s.edge f).tail ∧ ((s.step t).edge f).head = (s.edge f).head := by
  cases t with
  | east =>
    show (s.stepEast.edge f).tail = _ ∧ (s.stepEast.edge f).head = _
    cases hUR : s.UR with
    | nil =>
      obtain ⟨hE, -⟩ := stepEast_nil_fields s hUR
      have : s.stepEast.edge f = s.edge f := by
        simp [edge_def, hE, List.getElem?_append_left hf]
      rw [this]; exact ⟨rfl, rfl⟩
    | cons e UR' =>
      obtain ⟨hE, -⟩ := stepEast_cons_fields s e UR' hUR
      have : s.stepEast.edge f = if f = e then { s.edge f with missing := false } else s.edge f := by
        rw [edge_of_E_eq s _ hE f]
        by_cases hfe : f = e
        · subst hfe; simp [hf]
        · simp [Ne.symm hfe, hfe]
      rw [this]
      split_ifs <;> exact ⟨rfl, rfl⟩
  | face x y =>
    show ((s.stepFace x y).edge f).tail = _ ∧ ((s.stepFace x y).edge f).head = _
    rw [face_old s x y hf]; exact ⟨rfl, rfl⟩

theorem runSteps_edge_zero (w : List Step) :
    (runSteps w).edge 0 = ⟨0, 1, (runSteps w).edge 0 |>.missing⟩ := by
  induction w using List.reverseRecOn with
  | nil => simp [runSteps, KState.init, edge_def]
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    have h0 : 0 < (runSteps w).E.length := by
      have := (inv_runSteps w).wf.lt (runSteps w).active
        (by simp [(inv_runSteps w).wf.active_mem])
      omega
    obtain ⟨h1, h2⟩ := step_edge_old (runSteps w) t h0
    rw [ih] at h1 h2
    cases hh : ((runSteps w).step t).edge 0
    simp only [hh] at h1 h2 ⊢
    simp_all

theorem Inv.active_getElem {s : KState} (h : Inv s) :
    s.UL[s.UL.length - 1]? = some s.active := by
  have hne := h.wf.ne
  rw [List.getElem?_eq_getElem (by have := List.length_pos_iff.mpr hne; omega)]
  unfold active
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
  simp

/-- Lemma 2.8, list level, tails: the active edge starts at the initial vertex `0` of `λ_0` iff
`LL = []` and `|UL| = 1`. -/
theorem Inv.active_tail_zero {s : KState} (h : Inv s) :
    (s.edge s.active).tail = 0 ↔ (s.LL = [] ∧ s.UL.length = 1) := by
  have hpos := List.length_pos_iff.mpr h.wf.ne
  rw [h.L0 _ _ h.active_getElem]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

/-- Lemma 2.8, list level, heads: the active edge ends at the terminal vertex `1` of `λ_0` iff
`UR = []` and `|LR| = 1`. -/
theorem Inv.active_head_one {s : KState} (h : Inv s) :
    (s.edge s.active).head = 1 ↔ (s.UR = [] ∧ s.LR.length = 1) := h.R1

end KState

/-- Lemma 2.8 (initial endpoints) for the stage `m_{a, a+k}` (the procedure of `Z|[a, a+k]`, so
`λ_a` is its edge `0` and `λ_{a+k}` its active edge). -/
theorem lemma_2_8_tail_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ((stage ξ a k).edge (stage ξ a k).active).tail = ((stage ξ a k).edge 0).tail ↔
      ((Zwalk ξ a).1 = (Zwalk ξ (a + k)).1 ∧ (Zwalk ξ (a + k)).1 =
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).1)) := by
  have hI := inv_stage ξ a k
  have hst : stage ξ a k = runSteps ((List.range k).map (shiftSeq ξ a)) := stageN_eq_runSteps _ _
  have h0 : ((stage ξ a k).edge 0).tail = 0 := by
    rw [hst]; have := KState.runSteps_edge_zero ((List.range k).map (shiftSeq ξ a)); rw [this]
  rw [h0, hI.active_tail_zero]
  obtain ⟨h1, h2, h3, h4⟩ := lemma_2_7_lengths ξ a k
  have e1 : (stage ξ a k).LL = [] ↔ (stage ξ a k).LL.length = 0 := (List.length_eq_zero_iff).symm
  rw [e1]
  constructor
  · rintro ⟨h5, h6⟩
    constructor <;> omega
  · rintro ⟨h5, h6⟩
    constructor <;> omega

/-- Lemma 2.8 (terminal endpoints) for the stage `m_{a, a+k}`. -/
theorem lemma_2_8_head_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ((stage ξ a k).edge (stage ξ a k).active).head = ((stage ξ a k).edge 0).head ↔
      ((Zwalk ξ a).2 = (Zwalk ξ (a + k)).2 ∧ (Zwalk ξ (a + k)).2 =
        (Finset.Icc a (a + k)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => (Zwalk ξ j).2)) := by
  have hI := inv_stage ξ a k
  have hst : stage ξ a k = runSteps ((List.range k).map (shiftSeq ξ a)) := stageN_eq_runSteps _ _
  have h0 : ((stage ξ a k).edge 0).head = 1 := by
    rw [hst]; have := KState.runSteps_edge_zero ((List.range k).map (shiftSeq ξ a)); rw [this]
  rw [h0, hI.active_head_one]
  obtain ⟨h1, h2, h3, h4⟩ := lemma_2_7_lengths ξ a k
  have e1 : (stage ξ a k).UR = [] ↔ (stage ξ a k).UR.length = 0 := (List.length_eq_zero_iff).symm
  rw [e1]
  constructor
  · rintro ⟨h5, h6⟩
    constructor <;> omega
  · rintro ⟨h5, h6⟩
    constructor <;> omega

/-- Lemma 2.8 (initial endpoints), for `s ≤ t` in `ℤ`: the active edges `λ_s`, `λ_t` of the
KMSW procedure of `Z|[s,t]` have the same initial endpoint iff `L(s) = L(t) = min_{[s,t]} L`. -/
theorem lemma_2_8_tail (ξ : ℤ → Step) {s t : ℤ} (hst : s ≤ t) :
    let m := stage ξ s (t - s).toNat
    (m.edge m.active).tail = (m.edge 0).tail ↔
      ((Zwalk ξ s).1 = (Zwalk ξ t).1 ∧ (Zwalk ξ t).1 =
        (Finset.Icc s t).inf' (Finset.nonempty_Icc.mpr hst) (fun j => (Zwalk ξ j).1)) := by
  intro m
  have ht : s + ((t - s).toNat : ℤ) = t := by omega
  have := lemma_2_8_tail_stage ξ s (t - s).toNat
  simp only [ht] at this
  exact this

/-- Lemma 2.8 (terminal endpoints), for `s ≤ t` in `ℤ`. -/
theorem lemma_2_8_head (ξ : ℤ → Step) {s t : ℤ} (hst : s ≤ t) :
    let m := stage ξ s (t - s).toNat
    (m.edge m.active).head = (m.edge 0).head ↔
      ((Zwalk ξ s).2 = (Zwalk ξ t).2 ∧ (Zwalk ξ t).2 =
        (Finset.Icc s t).inf' (Finset.nonempty_Icc.mpr hst) (fun j => (Zwalk ξ j).2)) := by
  intro m
  have ht : s + ((t - s).toNat : ℤ) = t := by omega
  have := lemma_2_8_head_stage ξ s (t - s).toNat
  simp only [ht] at this
  exact this

end BipolarBusemann

end
