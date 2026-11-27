module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureWalk
public import BipolarBusemann.Internal.Quadrant.StructureInv
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Frozen.Infinite.HasOut
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane

/-!
# Quadrant map: no missing edges, a unique source and no sink (packet G0, map part)

Deterministic consequences of `L̂ ≥ 0` and of infinitely many weak running minima of `R̂`
(or of infinitely many times of `A_n`), via the invariants `KState.Inv`, `QInv`, `QInv2`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem LL_nil {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) : (stageN ζ k).LL = [] :=
  (lengths_nonneg hL k).1

theorem nv_step_le (s : KState) (t : Step) : s.nv ≤ (s.step t).nv := by
  cases t with
  | east =>
    show s.nv ≤ s.stepEast.nv
    cases hUR : s.UR with
    | nil => rw [(KState.stepEast_nil_fields s hUR).2.2.2.2.2.1]; omega
    | cons e UR' => rw [(KState.stepEast_cons_fields s e UR' hUR).2.2.2.2.2.1]
  | face x y =>
    show s.nv ≤ (s.stepFace x y).nv
    rw [KState.stepFace_nv]; omega

theorem nv_stageN_mono (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) : (stageN ζ a).nv ≤ (stageN ζ b).nv := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (nv_step_le _ _)

/-- A weak running minimum of `R̂` has an empty upper-right boundary. -/
theorem UR_nil_of_weakMin {ζ : ℕ → Step} {j : ℕ} (h : ∀ n < j, (ZwalkN ζ j).2 ≤ (ZwalkN ζ n).2) :
    (stageN ζ j).UR = [] := by
  have h3 := (lengths_stageN ζ j).2.2
  rw [walkMin_eq_last (f := fun i => (ZwalkN ζ i).2) j (fun i hi => by
    rcases Nat.lt_or_ge i j with hij | hij
    · exact h i hij
    · have : i = j := by omega
      subst this; exact le_rfl)] at h3
  exact List.length_eq_zero_iff.mp (by omega)

/-- With empty lower-left boundary, the only lower-left side vertex is the source `0`. -/
theorem ssV_eq_zero {s : KState} (h : KState.Inv s) (hLL : s.LL = []) : KState.ssV s = [0] := by
  have hne := h.wf.ne
  obtain ⟨a, l, hUL⟩ := List.exists_cons_of_ne_nil hne
  have := (h.L0 0 a (by simp [hUL])).mpr ⟨rfl, hLL⟩
  simp [KState.ssV, hUL, hLL, this]

theorem isActiveEdge_iff (ζ : ℕ → Step) (e : ℕ) :
    IsActiveEdge ζ e ↔ ∃ n, e < (stageN ζ n).E.length ∧ ((stageN ζ n).edge e).missing = false := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, KState.lamId_lt ζ i, KState.lamId_present ζ i⟩
  · rintro ⟨n, he, hm⟩
    obtain ⟨i, -, hi⟩ := KState.present_is_lam ζ n e he hm
    exact ⟨i, hi⟩

/-- A missing edge on the upper-right boundary stays there or becomes present. -/
theorem UR_or_present {ζ : ℕ → Step} {n e : ℕ} (he : e ∈ (stageN ζ n).UR) :
    ∀ k, n ≤ k → e ∈ (stageN ζ k).UR ∨
      (e < (stageN ζ k).E.length ∧ ((stageN ζ k).edge e).missing = false) := by
  intro k hnk
  induction k, hnk using Nat.le_induction with
  | base => exact Or.inl he
  | succ k hnk ih =>
    have hS := inv_stageN ζ k
    rcases ih with h1 | ⟨h1, h2⟩
    · cases hz : ζ k with
      | east =>
        have hs : stageN ζ (k + 1) = (stageN ζ k).stepEast := by
          show (stageN ζ k).step (ζ k) = _
          rw [hz]; rfl
        rw [hs]
        cases hUR : (stageN ζ k).UR with
        | nil => rw [hUR] at h1; simp at h1
        | cons e0 UR' =>
          obtain ⟨-, -, hUR', -⟩ := KState.stepEast_cons_fields _ e0 UR' hUR
          by_cases hee : e = e0
          · subst hee
            right
            obtain ⟨-, -, hlen, hem⟩ := KState.stepEast_cons_edge hS.wf hUR
            have helt : e < (stageN ζ k).E.length := hS.wf.lt e (by simp [hUR])
            exact ⟨by omega, hem⟩
          · left
            rw [hUR']
            rw [hUR] at h1
            simpa [hee] using h1
      | face x y =>
        left
        have hs : stageN ζ (k + 1) = (stageN ζ k).stepFace x y := by
          show (stageN ζ k).step (ζ k) = _
          rw [hz]; rfl
        rw [hs, KState.stepFace_UR]
        exact List.mem_append_right _ h1
    · right
      obtain ⟨-, -, g3⟩ := step_edge_old (stageN ζ k) (ζ k) h1
      exact ⟨lt_of_lt_of_le h1 (step_length_le _ _), g3 h2⟩

/-- **No missing edges.** If the weak running minima of `R̂` are infinitely many and `L̂ ≥ 0`, every
edge id created at some stage is eventually present. -/
theorem exists_stage_present {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hwm : {j : ℕ | ∀ n < j, (ZwalkN ζ j).2 ≤ (ZwalkN ζ n).2}.Infinite) {n e : ℕ}
    (he : e < (stageN ζ n).E.length) :
    ∃ k, e < (stageN ζ k).E.length ∧ ((stageN ζ k).edge e).missing = false := by
  by_cases hm : ((stageN ζ n).edge e).missing = false
  · exact ⟨n, he, hm⟩
  · have hm' : ((stageN ζ n).edge e).missing = true := by simpa using hm
    have hq := qinv2_stageN ζ n
    have hUR : e ∈ (stageN ζ n).UR := by
      rcases hq.miss e he hm' with h | h
      · exact h
      · rw [LL_nil hL n] at h; simp at h
    obtain ⟨j, hj, hjn⟩ := hwm.exists_gt n
    have hnil := UR_nil_of_weakMin hj
    rcases UR_or_present hUR j hjn.le with h | h
    · rw [hnil] at h; simp at h
    · exact ⟨j, h⟩

theorem isActiveEdge_of_lt {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hwm : {j : ℕ | ∀ n < j, (ZwalkN ζ j).2 ≤ (ZwalkN ζ n).2}.Infinite) {n e : ℕ}
    (he : e < (stageN ζ n).E.length) : IsActiveEdge ζ e :=
  (isActiveEdge_iff ζ e).mpr (exists_stage_present hL hwm he)

/-- The vertex `0` (initial vertex of `λ_0`) receives no active edge. -/
theorem source_no_in (ζ : ℕ → Step) {e : ℕ} (he : IsActiveEdge ζ e) : edgeEnd ζ e true ≠ some 0 := by
  obtain ⟨n, hn, hm⟩ := (isActiveEdge_iff ζ e).mp he
  rw [edgeEnd_eq ζ hn true]
  simp only [ite_true, ne_eq, Option.some.injEq]
  intro h0
  have hS := inv_stageN ζ n
  exact hS.src_pres e hn hm (by rw [h0]; exact hS.zero_ss)

/-- Every vertex `v ≠ 0` created at some stage is the terminal vertex of an active edge. -/
theorem source_unique {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hwm : {j : ℕ | ∀ n < j, (ZwalkN ζ j).2 ≤ (ZwalkN ζ n).2}.Infinite) {v : ℕ}
    (hv : ∃ k, v < (stageN ζ k).nv) (hv0 : v ≠ 0) :
    ∃ e, IsActiveEdge ζ e ∧ edgeEnd ζ e true = some v := by
  obtain ⟨k, hk⟩ := hv
  obtain ⟨j, hj, hjk⟩ := hwm.exists_gt k
  have hnv := nv_stageN_mono ζ hjk.le
  have hq := qinv2_stageN ζ j
  have hS := inv_stageN ζ j
  rcases hq.vin v (by omega) with h1 | ⟨e, he, hhe⟩
  · rw [ssV_eq_zero hS (LL_nil hL j)] at h1
    simp at h1; exact absurd h1 hv0
  · refine ⟨e, isActiveEdge_of_lt hL hwm he, ?_⟩
    rw [edgeEnd_eq ζ he true]; simp [hhe]

/-- The vertex `0` has an outgoing edge. -/
theorem source_hasOut (ζ : ℕ → Step) : HasOut ζ 0 := ⟨0, endId_zero_false ζ⟩

theorem endId_false_eq (ζ : ℕ → Step) (i : ℕ) :
    endId ζ i false = ((stageN ζ i).edge (lamId ζ i)).tail := by
  simp [endId, lamId]

/-- At a time `n ≥ 1` of `A_n` the upper-right boundary before the step is empty and the step is
`(1, -1)`. -/
theorem UR_nil_before_cut {ζ : ℕ → Step} {n : ℕ} (hn : 1 ≤ n) (hA : ζ ∈ quadA n) :
    (stageN ζ (n - 1)).UR = [] := by
  apply UR_nil_of_weakMin
  intro i hi
  have h1 := hA i (by omega)
  have hz := step_east_of_quadA hn hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz hi ⊢
  have h2 := congrArg Prod.snd (ZwalkN_succ ζ m)
  rw [hz] at h2
  simp only [Step.vec, Prod.snd_add] at h2
  omega

/-- **No sink.** Every created vertex has an outgoing active edge (it is the initial vertex of some
`λ_k`). -/
theorem no_sink {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) {v : ℕ}
    (hv : ∃ k, v < (stageN ζ k).nv) : HasOut ζ v := by
  obtain ⟨k, hk⟩ := hv
  obtain ⟨n, hn, hkn⟩ := hinf.exists_gt (k + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
  have hn1 : 1 ≤ m + 1 := hn.1
  have hUR : (stageN ζ m).UR = [] := by
    simpa using UR_nil_before_cut hn1 hn.2.1
  have hz : ζ m = Step.east := by
    simpa using step_east_of_quadA hn1 hn.2.1
  have hnv := nv_stageN_mono ζ (show k ≤ m by omega)
  have hq := qinv2_stageN ζ m
  have hS := inv_stageN ζ m
  have hs : stageN ζ (m + 1) = (stageN ζ m).stepEast := by
    show (stageN ζ m).step (ζ m) = _
    rw [hz]; rfl
  rcases hq.vout v (by omega) with h1 | ⟨e, he, hhe⟩
  · refine ⟨m + 1, ?_⟩
    have hurV : KState.urV (stageN ζ m) = [((stageN ζ m).edge (stageN ζ m).active).head] := by
      simp [KState.urV, hUR]
    rw [hurV] at h1
    have hv' : v = ((stageN ζ m).edge (stageN ζ m).active).head := by simpa using h1
    obtain ⟨hE, hUL, -⟩ := KState.stepEast_nil_fields _ hUR
    have new : (stageN ζ m).stepEast.edge (stageN ζ m).E.length =
        ⟨((stageN ζ m).edge (stageN ζ m).active).head, (stageN ζ m).nv, false⟩ := by
      rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
      simp
    have hact : (stageN ζ m).stepEast.active = (stageN ζ m).E.length := by
      apply active_eq; rw [hUL]; simp
    rw [endId_false_eq, lamId, hs, hact, new, hv']
  · have hm : ((stageN ζ m).edge e).missing = false := by
      by_contra hm
      have hm' : ((stageN ζ m).edge e).missing = true := by simpa using hm
      rcases hq.miss e he hm' with h | h
      · rw [hUR] at h; simp at h
      · rw [LL_nil hL m] at h; simp at h
    obtain ⟨i, him, hi⟩ := KState.present_is_lam ζ m e he hm
    refine ⟨i, ?_⟩
    rw [endId_false_eq, hi]
    obtain ⟨-, h2, -⟩ := stageN_edge_old ζ him (hi ▸ KState.lamId_lt ζ i)
    rw [← h2]; exact hhe

end BipolarBusemann.Internal.Quadrant

end
