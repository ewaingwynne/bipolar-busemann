module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutInv
public import BipolarBusemann.Internal.Quadrant.StructureMap

/-!
# Quadrant map: the cut invariant along `stageN`, and monotonicity of boundary vertex sets (packet G1)

* `cutInv_stageN`: `CutInv (stageN ζ m) (stageN ζ k)` for `k > m` as long as the upper-left boundary
  stays longer than at the base stage;
* `OnUpper.step`, `OnLR.step`: a vertex on the upper boundary (resp. the lower-right boundary) of the
  next stage was on it before or is new.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem UL_length_stageN {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) :
    ((stageN ζ k).UL.length : ℤ) = (ZwalkN ζ k).1 + 1 := (lengths_nonneg hL k).2

theorem stageN_succ_eq_stepEast {ζ : ℕ → Step} {m : ℕ} (hz : ζ m = Step.east) :
    stageN ζ (m + 1) = (stageN ζ m).stepEast := by
  show (stageN ζ m).step (ζ m) = _
  rw [hz]; rfl

theorem cutInv_stageN {ζ : ℕ → Step} {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) {k : ℕ} (hk : m + 1 ≤ k)
    (hwin : ∀ i, m + 1 ≤ i → i ≤ k → (stageN ζ m).UL.length < (stageN ζ i).UL.length) :
    CutInv (stageN ζ m) (stageN ζ k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [stageN_succ_eq_stepEast hz]
    exact CutInv.base (inv_stageN ζ m) hUR
  | succ k hk ih =>
    have ih' := ih (fun i h1 h2 => hwin i h1 (by omega))
    exact CutInv.step (inv_stageN ζ k) ih' (nv_stageN_mono ζ (by omega : m ≤ k))
      (hwin k hk (by omega)) (ζ k) (hwin (k + 1) (by omega) le_rfl)

/-- Vertices on the upper boundary: tails/heads of upper-left edges, and the upper-right side. -/
def OnUpper (s : KState) (v : ℕ) : Prop :=
  (∃ e ∈ s.UL, (s.edge e).tail = v ∨ (s.edge e).head = v) ∨ v ∈ KState.urV s

/-- Vertices on the lower-right boundary. -/
def OnLR (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v

theorem OnUpper.stepEast_cons {s : KState} (h : KState.Inv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') {v : ℕ} (hv : OnUpper s.stepEast v) : OnUpper s v := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  have hact : s.stepEast.active = e := by
    apply active_eq; rw [hUL]; simp
  have hurV : KState.urV s = (s.edge s.active).head :: (s.edge e).head ::
      UR'.map (fun e => (s.edge e).head) := by simp [KState.urV, hUR]
  have hurV' : KState.urV s.stepEast = (s.edge e).head :: UR'.map (fun e => (s.edge e).head) := by
    simp only [KState.urV, hact, hUR', (hth _).2]
  rcases hv with ⟨f, hf, hfv⟩ | hv
  · rw [hUL] at hf
    rw [(hth f).1, (hth f).2] at hfv
    rcases List.mem_append.mp hf with hf | hf
    · exact Or.inl ⟨f, hf, hfv⟩
    · have : f = e := by simpa using hf
      subst this
      right
      rw [hurV]
      rcases hfv with h1 | h1
      · rw [Inv.ur_first h hUR] at h1; rw [← h1]; simp
      · rw [← h1]; simp
  · right
    rw [hurV'] at hv
    rw [hurV]; exact List.mem_cons_of_mem _ hv

theorem OnUpper.stepEast_nil {s : KState} (h : KState.Inv s) (hUR : s.UR = []) {v : ℕ}
    (hv : OnUpper s.stepEast v) : OnUpper s v ∨ s.nv ≤ v := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields s hUR
  have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
  have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hact : s.stepEast.active = s.E.length := by
    apply active_eq; rw [hUL]; simp
  have hurV : KState.urV s = [(s.edge s.active).head] := by simp [KState.urV, hUR]
  rcases hv with ⟨f, hf, hfv⟩ | hv
  · rw [hUL] at hf
    rcases List.mem_append.mp hf with hf | hf
    · have hflt : f < s.E.length := hw.lt f (by simp [hf])
      rw [old f hflt] at hfv
      exact Or.inl (Or.inl ⟨f, hf, hfv⟩)
    · have : f = s.E.length := by simpa using hf
      subst this
      rw [new] at hfv
      rcases hfv with h1 | h1
      · left; right; rw [hurV]; simp only at h1; simp [h1]
      · right; simp only at h1; omega
  · simp only [KState.urV, hact, hUR', new, List.map_nil, List.mem_singleton] at hv
    right; omega

theorem OnUpper.stepFace {s : KState} (h : KState.Inv s) (x y : ℕ) {v : ℕ}
    (hv : OnUpper (s.stepFace x y) v) : OnUpper s v ∨ s.nv ≤ v := by
  have hw := h.wf
  have old : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => KState.face_old s x y hf
  have hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i) =
      ⟨s.nv + KState.fm s x + i,
        if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s, true⟩ :=
    fun i hi => KState.face_mR s x y hi
  have hUL := KState.stepFace_UL s x y
  have hUR := KState.stepFace_UR s x y
  have hact : (s.stepFace x y).active = s.E.length + KState.fm s x := by
    apply active_eq; rw [hUL]; simp
  have hlamF : (s.stepFace x y).edge (s.E.length + KState.fm s x) =
      ⟨if 0 < KState.fm s x then s.nv else KState.fu s x,
        if 0 < y then s.nv + KState.fm s x else KState.ft s, false⟩ := KState.face_lam s x y
  have hjk : KState.fj s x < s.UL.length := KState.faceJ_lt x (List.length_pos_iff.mpr hw.ne)
  have hft : OnUpper s (KState.ft s) := by
    right
    simp [KState.urV, KState.ft]
  have hfu : OnUpper s (KState.fu s x) := by
    left
    have hfu' : KState.fu s x = (s.edge s.UL[KState.fj s x]).tail := by
      unfold KState.fu
      rw [List.drop_eq_getElem_cons hjk]
      rfl
    exact ⟨_, List.getElem_mem hjk, Or.inl hfu'.symm⟩
  rcases hv with ⟨f, hf, hfv⟩ | hv
  · rw [hUL] at hf
    rcases List.mem_append.mp hf with hf | hf
    · have hf' : f ∈ s.UL := List.mem_of_mem_take hf
      have hflt : f < s.E.length := hw.lt f (by simp [hf'])
      rw [old f hflt] at hfv
      exact Or.inl (Or.inl ⟨f, hf', hfv⟩)
    · have : f = s.E.length + KState.fm s x := by simpa using hf
      subst this
      rw [hlamF] at hfv
      rcases hfv with h1 | h1
      · simp only at h1
        by_cases hm : 0 < KState.fm s x
        · right; simp only [hm, ↓reduceIte] at h1; omega
        · simp only [hm, ↓reduceIte] at h1
          left; rw [← h1]; exact hfu
      · simp only at h1
        by_cases hy : 0 < y
        · right; simp only [hy, ↓reduceIte] at h1; omega
        · simp only [hy, ↓reduceIte] at h1
          left; rw [← h1]; exact hft
  · have hurV' : KState.urV (s.stepFace x y) =
        (if 0 < y then s.nv + KState.fm s x else KState.ft s) ::
          (((List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i)).map
            (fun e => ((s.stepFace x y).edge e).head) ++
            s.UR.map (fun e => ((s.stepFace x y).edge e).head)) := by
      simp only [KState.urV, hact, hlamF, hUR, List.map_append]
    rw [hurV'] at hv
    rcases List.mem_cons.mp hv with h1 | h1
    · by_cases hy : 0 < y
      · right; simp only [hy, ↓reduceIte] at h1; omega
      · simp only [hy, ↓reduceIte] at h1
        left; rw [h1]; exact hft
    · rcases List.mem_append.mp h1 with h2 | h2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hi' := List.mem_range.mp hi
        rw [hmR i hi']
        simp only
        split_ifs
        · right; omega
        · left; exact hft
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        have hflt : f < s.E.length := hw.lt f (by simp [hf])
        rw [old f hflt]
        left; right
        simp only [KState.urV, List.mem_cons, List.mem_map]
        exact Or.inr ⟨f, hf, rfl⟩

theorem OnUpper.step {s : KState} (h : KState.Inv s) (t : Step) {v : ℕ}
    (hv : OnUpper (s.step t) v) : OnUpper s v ∨ s.nv ≤ v := by
  cases t with
  | east =>
    have hv' : OnUpper s.stepEast v := hv
    cases hUR : s.UR with
    | nil => exact OnUpper.stepEast_nil h hUR hv'
    | cons e UR' => exact Or.inl (OnUpper.stepEast_cons h hUR hv')
  | face x y => exact OnUpper.stepFace h x y hv

theorem onUpper_stageN {ζ : ℕ → Step} {j k : ℕ} (hjk : j ≤ k) {v : ℕ}
    (hv : OnUpper (stageN ζ k) v) (hvj : v < (stageN ζ j).nv) : OnUpper (stageN ζ j) v := by
  induction k, hjk using Nat.le_induction with
  | base => exact hv
  | succ k hk ih =>
    rcases OnUpper.step (inv_stageN ζ k) (ζ k) hv with h1 | h1
    · exact ih h1
    · have := nv_stageN_mono ζ hk
      omega

theorem OnLR.step {s : KState} (h : KState.Inv s) (hq : QInv s) (t : Step) {v : ℕ}
    (hv : OnLR (s.step t) v) : OnLR s v ∨ s.nv ≤ v := by
  have hw := h.wf
  cases t with
  | east =>
    have hv' : OnLR s.stepEast v := hv
    cases hUR : s.UR with
    | cons e UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
      obtain ⟨hth, -⟩ := KState.stepEast_cons_edge hw hUR
      obtain ⟨f, hf, hfv⟩ := hv'
      rw [hLR] at hf
      rw [(hth f).1, (hth f).2] at hfv
      exact Or.inl ⟨f, hf, hfv⟩
    | nil =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields s hUR
      have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
        intro f hf
        rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
      have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
        rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
        simp
      obtain ⟨f, hf, hfv⟩ := hv'
      rw [hLR] at hf
      rcases List.mem_append.mp hf with hf | hf
      · have hflt : f < s.E.length := hw.lt f (by simp [hf])
        rw [old f hflt] at hfv
        exact Or.inl ⟨f, hf, hfv⟩
      · have : f = s.E.length := by simpa using hf
        subst this
        rw [new] at hfv
        rcases hfv with h1 | h1
        · left
          have hne : s.LR ≠ [] := h.lrne
          obtain ⟨e0, he0⟩ : ∃ e0, s.LR.getLast? = some e0 := by
            cases hh : s.LR.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hne
            | some a => exact ⟨a, rfl⟩
          have hurV : KState.urV s = [(s.edge s.active).head] := by simp [KState.urV, hUR]
          have := hq.lrend e0 _ he0 (by rw [hurV]; rfl)
          refine ⟨e0, List.mem_of_getLast? he0, Or.inr ?_⟩
          simp only at h1
          rw [this, ← h1]; rfl
        · right; simp only at h1; omega
  | face x y =>
    have hv' : OnLR (s.stepFace x y) v := hv
    obtain ⟨f, hf, hfv⟩ := hv'
    rw [KState.stepFace_LR] at hf
    have hflt : f < s.E.length := hw.lt f (by simp [hf])
    rw [KState.face_old s x y hflt] at hfv
    exact Or.inl ⟨f, hf, hfv⟩

theorem onLR_stageN {ζ : ℕ → Step} {j k : ℕ} (hjk : j ≤ k) {v : ℕ}
    (hv : OnLR (stageN ζ k) v) (hvj : v < (stageN ζ j).nv) : OnLR (stageN ζ j) v := by
  induction k, hjk using Nat.le_induction with
  | base => exact hv
  | succ k hk ih =>
    rcases OnLR.step (inv_stageN ζ k) (qinv_stageN ζ k) (ζ k) hv with h1 | h1
    · exact ih h1
    · have := nv_stageN_mono ζ hk
      omega

end BipolarBusemann.Internal.Quadrant

end
