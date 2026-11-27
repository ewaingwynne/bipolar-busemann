module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureMap
public import BipolarBusemann.Internal.Quadrant.QInv
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Frozen.Infinite.HasOut

/-!
# Lemma 4.3 (packet B1): vertices that never become the tail of an active edge

`InV s v` : `v` is the tail of an upper-left edge or lies in `urV s` (the vertices on which
the next active edge can start).  New vertices created in the middle of a lower-left chain of a face
step (`Sk`) are never in `InV` again, hence never carry an outgoing edge (`not_hasOut_of_chunk`):
Remark 2.4 of the paper.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The vertices from which the next active edge can start. -/
def InV (s : KState) (v : ℕ) : Prop :=
  (∃ e ∈ s.UL, (s.edge e).tail = v) ∨ v ∈ KState.urV s

theorem inV_active {s : KState} (h : KState.Inv s) : InV s (s.edge s.active).tail :=
  Or.inl ⟨s.active, h.wf.active_mem, rfl⟩

theorem inV_lt {s : KState} (h : KState.Inv s) {v : ℕ} (hv : InV s v) : v < s.nv := by
  rcases hv with ⟨e, he, rfl⟩ | hv
  · exact (h.wf.edge_lt (h.wf.lt e (by simp [he]))).1
  · exact h.urV_lt v hv

theorem inV_stepEast {s : KState} (h : KState.Inv s) {v : ℕ} (hv : InV s.stepEast v) :
    InV s v ∨ v = s.nv := by
  have hact : (s.edge s.active).head ∈ KState.urV s := by simp [KState.urV]
  cases hUR : s.UR with
  | nil =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, -⟩ := KState.stepEast_nil_fields s hUR
    rcases hv with ⟨e, he, rfl⟩ | hv
    · rw [hUL] at he
      rcases List.mem_append.mp he with he | he
      · left; left
        exact ⟨e, he, ((stepEast_edge_old s (h.wf.lt e (by simp [he]))).1).symm⟩
      · left; right
        rw [List.mem_singleton] at he
        subst he
        rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
        simpa using hact
    · right
      have : KState.urV s.stepEast = [s.stepEast.edge s.stepEast.active |>.head] := by
        simp [KState.urV, hUR']
      rw [this] at hv
      have h1 : s.stepEast.active = s.E.length := KState.active_stepEast_nil hUR
      rw [h1, KState.edge_def, hE, List.getElem?_append_right (le_refl _)] at hv
      simpa using hv
  | cons e UR' =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, -⟩ := KState.stepEast_cons_fields s e UR' hUR
    obtain ⟨hed, -⟩ := KState.stepEast_cons_edge h.wf hUR
    have hee : (s.edge e).tail = (s.edge s.active).head := Inv.ur_first h hUR
    left
    rcases hv with ⟨f, hf, rfl⟩ | hv
    · rw [hUL] at hf
      rcases List.mem_append.mp hf with hf | hf
      · left; exact ⟨f, hf, (hed f).1.symm⟩
      · rw [List.mem_singleton] at hf
        subst hf
        right
        rw [(hed f).1, hee]; exact hact
    · right
      have hact' : s.stepEast.active = e := KState.active_stepEast_cons hUR
      simp only [KState.urV, hact', hUR', List.mem_cons, List.mem_map] at hv ⊢
      rcases hv with hv | ⟨f, hf, rfl⟩
      · right; exact ⟨e, by simp [hUR], by rw [hv]; exact ((hed e).2).symm⟩
      · right; exact ⟨f, by simp [hUR, hf], ((hed f).2).symm⟩

theorem inV_stepFace {s : KState} (h : KState.Inv s) (x y : ℕ) {v : ℕ}
    (hv : InV (s.stepFace x y) v) : InV s v ∨ v = s.nv ∨ s.nv + KState.fm s x ≤ v := by
  have hlt : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f := fun f hf => KState.face_old s x y hf
  have hfu : InV s (KState.fu s x) := by
    left
    have hk : 0 < s.UL.length := List.length_pos_iff.mpr h.wf.ne
    have hj : KState.fj s x < s.UL.length := KState.faceJ_lt x hk
    refine ⟨(s.UL.drop (KState.fj s x)).headD 0, ?_, rfl⟩
    have : (s.UL.drop (KState.fj s x)).headD 0 = s.UL[KState.fj s x] := by
      rw [List.headD_eq_head?_getD, List.head?_drop]; simp [hj]
    rw [this]; exact List.getElem_mem _
  have hft : (s.edge s.active).head ∈ KState.urV s := by simp [KState.urV]
  rcases hv with ⟨e, he, rfl⟩ | hv
  · rw [KState.stepFace_UL] at he
    rcases List.mem_append.mp he with he | he
    · left; left
      have he' := List.mem_of_mem_take he
      exact ⟨e, he', by rw [hlt e (h.wf.lt e (by simp [he']))]⟩
    · rw [List.mem_singleton] at he
      subst he
      rw [KState.face_lam]
      by_cases hm : 0 < KState.fm s x
      · right; left; simp [KState.faceLam, hm]
      · left; simpa [KState.faceLam, hm] using hfu
  · simp only [KState.urV, List.mem_cons, List.mem_map] at hv
    rcases hv with hv | ⟨f, hf, rfl⟩
    · rw [KState.active_stepFace, KState.face_lam] at hv
      by_cases hy : 0 < y
      · right; right; simp [KState.faceLam, hy] at hv; omega
      · left; right
        have : v = KState.ft s := by simpa [KState.faceLam, hy] using hv
        rw [this]; exact hft
    · rw [KState.stepFace_UR] at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hi' := List.mem_range.mp hi
        rw [KState.face_mR s x y hi']
        by_cases hc : i + 1 < y
        · right; right; simp [hc]; omega
        · left; right
          simp only [hc, ite_false]
          exact hft
      · left; right
        rw [hlt f (h.wf.lt f (by simp [hf]))]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- A vertex id below `nv` that is not in `InV`. -/
def Sk (s : KState) (w : ℕ) : Prop := w < s.nv ∧ ¬ InV s w

theorem sk_step {s : KState} (h : KState.Inv s) (t : Step) {w : ℕ} (hw : Sk s w) :
    Sk (s.step t) w := by
  refine ⟨lt_of_lt_of_le hw.1 (nv_step_le s t), fun hv => ?_⟩
  cases t with
  | east =>
    rcases inV_stepEast h hv with hv | hv
    · exact hw.2 hv
    · exact absurd hw.1 (by omega)
  | face x y =>
    rcases inV_stepFace h x y hv with hv | hv | hv
    · exact hw.2 hv
    · exact absurd hw.1 (by omega)
    · exact absurd hw.1 (by omega)

theorem sk_stageN {ζ : ℕ → Step} {n : ℕ} {w : ℕ} (hw : Sk (stageN ζ n) w) {j : ℕ} (hj : n ≤ j) :
    Sk (stageN ζ j) w := by
  induction j, hj using Nat.le_induction with
  | base => exact hw
  | succ j _ ih => exact sk_step (inv_stageN ζ j) (ζ j) ih

theorem endId_false_eq' (ζ : ℕ → Step) (i : ℕ) :
    endId ζ i false = ((stageN ζ i).edge (stageN ζ i).active).tail := by
  simp [endId]

theorem endId_lt_nv (ζ : ℕ → Step) (i : ℕ) : endId ζ i false < (stageN ζ i).nv := by
  rw [endId_false_eq']
  exact inV_lt (inv_stageN ζ i) (inV_active (inv_stageN ζ i))

/-- A vertex that is skipped at stage `n + 1` and not yet present at stage `n` never carries an
outgoing edge. -/
theorem not_hasOut_of_sk (ζ : ℕ → Step) {n w : ℕ} (hn : (stageN ζ n).nv ≤ w)
    (hw : Sk (stageN ζ (n + 1)) w) : ¬ HasOut ζ w := by
  rintro ⟨j, hj⟩
  by_cases hjn : j ≤ n
  · have h1 := endId_lt_nv ζ j
    have h2 := nv_stageN_mono ζ hjn
    omega
  · have hj' : n + 1 ≤ j := by omega
    have := sk_stageN hw hj'
    rw [← hj, endId_false_eq'] at this
    exact this.2 (inV_active (inv_stageN ζ j))

/-- The skipped vertices of a face step with `m = fm` new lower-left edges. -/
theorem sk_face {ζ : ℕ → Step} {n x y c : ℕ} (hz : ζ n = Step.face x y) (hc : 1 ≤ c)
    (hcm : c < KState.fm (stageN ζ n) x) :
    Sk (stageN ζ (n + 1)) ((stageN ζ n).nv + c) := by
  have hs : stageN ζ (n + 1) = (stageN ζ n).stepFace x y := by
    rw [KState.stageN_succ, hz]; rfl
  rw [hs]
  refine ⟨?_, fun hv => ?_⟩
  · rw [KState.stepFace_nv]; omega
  · rcases inV_stepFace (inv_stageN ζ n) x y hv with hv | hv | hv
    · have := inV_lt (inv_stageN ζ n) hv; omega
    · omega
    · omega

end BipolarBusemann.Internal.Section4

end
