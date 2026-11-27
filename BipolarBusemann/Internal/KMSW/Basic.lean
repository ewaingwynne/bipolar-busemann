module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarBusemann.Frozen.KMSW.KState_wf
public import BipolarBusemann.Frozen.KMSW.KState_active
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.KMSW.KState_outerCycle
public import BipolarBusemann.Frozen.KMSW.KState_faceCycle
public import BipolarBusemann.Frozen.KMSW.KState_cycles
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# KMSW procedure: basic API for the list-level invariants (packet K0)

`edge`/`active` lookups, the Prop form `WfP` of `KState.wf`, and the vertex lists `ssV`, `urV` used by the
invariants of `BipolarBusemann.Internal.KMSW.Inv`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem edge_def (s : KState) (e : ℕ) : s.edge e = s.E[e]?.getD ⟨0, 0, false⟩ := by
  simp [KState.edge, List.getD_eq_getElem?_getD]

theorem edge_of_lt (s : KState) {e : ℕ} (h : e < s.E.length) : s.edge e = s.E[e] := by
  simp [edge_def, h]

theorem edge_of_ge (s : KState) {e : ℕ} (h : s.E.length ≤ e) : s.edge e = ⟨0, 0, false⟩ := by
  simp [edge_def, List.getElem?_eq_none h]

/-- Reading an edge after replacing the record of edge `e` by the same record with `missing := false`. -/
theorem edge_set_present (s : KState) (e f : ℕ) :
    ({ s with E := s.E.set e { s.edge e with missing := false } } : KState).edge f =
      if f = e then { s.edge f with missing := false } else s.edge f := by
  simp only [edge_def, List.getElem?_set]
  by_cases hfe : f = e
  · subst hfe
    by_cases h : f < s.E.length
    · simp [h]
    · simp [h, List.getElem?_eq_none (not_lt.mp h)]
  · simp [Ne.symm hfe, hfe]

theorem edge_append_left (s : KState) (l : List ERec) {f : ℕ} (h : f < s.E.length) :
    ({ s with E := s.E ++ l } : KState).edge f = s.edge f := by
  simp [edge_def, List.getElem?_append_left h]

theorem active_append (s : KState) (l : List ℕ) (e : ℕ) :
    ({ s with UL := l ++ [e] } : KState).active = e := by
  simp [KState.active]

/-- The `Prop` form of `KState.wf`, with the cycle conditions packaged as a permutation of the dart range. -/
structure WfP (s : KState) : Prop where
  ne : s.UL ≠ []
  lt : ∀ e ∈ s.UL ++ s.UR ++ s.LR ++ s.LL, e < s.E.length
  vlt : ∀ r ∈ s.E, r.tail < s.nv ∧ r.head < s.nv
  ul : ∀ e ∈ s.UL, (s.edge e).missing = false
  lr : ∀ e ∈ s.LR, (s.edge e).missing = false
  ur : ∀ e ∈ s.UR, (s.edge e).missing = true
  ll : ∀ e ∈ s.LL, (s.edge e).missing = true
  perm : s.cycles.flatten.Perm (List.range (2 * s.E.length))

theorem wf_iff (s : KState) : s.wf = true ↔ WfP s := by
  constructor
  · intro h
    simp only [KState.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨h1, fun e he => by simpa using h2 e he, fun r hr => by simpa using h3 r hr,
      h4, h5, h6, h7, ?_⟩
    have hnd : s.cycles.flatten.Nodup := h8
    have hsub : s.cycles.flatten ⊆ List.range (2 * s.E.length) := by
      intro d hd; simpa using h10 d hd
    exact List.Subperm.perm_of_length_le (hnd.subperm hsub) (by simpa using h9.ge)
  · intro h
    simp only [KState.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      and_assoc]
    refine ⟨h.ne, fun e he => by simpa using h.lt e he, fun r hr => by simpa using h.vlt r hr,
      h.ul, h.lr, h.ur, h.ll, h.perm.nodup_iff.mpr (List.nodup_range), by simpa using h.perm.length_eq,
      fun d hd => ?_⟩
    have := h.perm.subset hd
    simpa using this
end KState

end BipolarBusemann

end
