module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Basic

/-!
# KMSW procedure: the list-level invariant `Inv` and its preservation under `stepEast`
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Vertices on the lower-left boundary, together with the initial vertex of the upper-left boundary. -/
def ssV (s : KState) : List ℕ :=
  (s.edge (s.UL.headD 0)).tail :: s.LL.map (fun e => (s.edge e).head)

/-- The terminal vertex of the active edge together with the heads of the upper-right boundary. -/
def urV (s : KState) : List ℕ :=
  (s.edge s.active).head :: s.UR.map (fun e => (s.edge e).head)

/-- The list-level invariant of reachable states (the strengthening of `KState.wf`). -/
structure Inv (s : KState) : Prop where
  wf : WfP s
  nv2 : 2 ≤ s.nv
  lrne : s.LR ≠ []
  disj : ∀ e ∈ s.UR, e ∉ s.LL
  src_pres : ∀ e < s.E.length, (s.edge e).missing = false → (s.edge e).head ∉ ssV s
  src_ll : ∀ e ∈ s.LL, (s.edge e).tail ∈ ssV s ∧ (s.edge e).head ∈ ssV s
  snk_pres : ∀ e < s.E.length, (s.edge e).missing = false → (s.edge e).tail ∉ urV s
  ur_nodup : (urV s).Nodup
  ur_chain : s.UR.map (fun e => (s.edge e).tail) = (urV s).dropLast
  ur_ss : ∀ v ∈ urV s, v ∉ ssV s
  zero_ss : 0 ∈ ssV s
  L0 : ∀ j e, s.UL[j]? = some e → ((s.edge e).tail = 0 ↔ (j = 0 ∧ s.LL = []))
  R1 : (s.edge s.active).head = 1 ↔ (s.UR = [] ∧ s.LR.length = 1)
  R2 : ∀ i e, s.UR[i]? = some e → ((s.edge e).head = 1 ↔ (i + 1 = s.UR.length ∧ s.LR.length = 1))

theorem WfP.ur_nodup {s : KState} (h : WfP s) : s.UR.Nodup := by
  have h1 : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have h2 : s.outerCycle.Nodup := by
    simp only [cycles, List.flatten_cons] at h1
    exact (List.nodup_append.mp h1).1
  simp only [outerCycle, List.nodup_append] at h2
  obtain ⟨⟨⟨_, h3, _⟩, _⟩, _⟩ := h2
  exact List.Nodup.of_map _ h3

theorem WfP.ssV_lt {s : KState} (h : WfP s) : ∀ v ∈ ssV s, v < s.nv := by
  intro v hv
  simp only [ssV, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨e, he, rfl⟩
  · have hm : s.UL.headD 0 ∈ s.UL := by
      cases hUL : s.UL with
      | nil => exact absurd hUL h.ne
      | cons a l => simp
    have hl := h.lt (s.UL.headD 0) (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hm)))
    rw [edge_of_lt s hl]
    exact (h.vlt _ (List.getElem_mem _)).1
  · have hl := h.lt e (by simp [he])
    rw [edge_of_lt s hl]
    exact (h.vlt _ (List.getElem_mem _)).2

theorem WfP.edge_lt {s : KState} (h : WfP s) {e : ℕ} (he : e < s.E.length) :
    (s.edge e).tail < s.nv ∧ (s.edge e).head < s.nv := by
  rw [edge_of_lt s he]
  exact h.vlt _ (List.getElem_mem _)

theorem WfP.active_mem {s : KState} (h : WfP s) : s.active ∈ s.UL := by
  unfold active
  rw [List.getLast?_eq_getLast_of_ne_nil h.ne]
  simpa using List.getLast_mem h.ne

theorem Inv.urV_lt {s : KState} (h : Inv s) : ∀ v ∈ urV s, v < s.nv := by
  intro v hv
  simp only [urV, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨e, he, rfl⟩
  · exact (h.wf.edge_lt (h.wf.lt s.active (by simp [h.wf.active_mem]))).2
  · exact (h.wf.edge_lt (h.wf.lt e (by simp [he]))).2

end KState

end BipolarBusemann

end
