module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Lemma28

/-!
# KMSW procedure: the total-function defaults are never used on reachable states

For `s = runSteps w` (indeed for every `s` with `KState.Inv s`, hence `KState.wf s`): the `getD`/`headD`/
`getLast?.getD` defaults of `KState.edge`, `KState.active` and `KState.stepFace` are never used.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- `UL` is non-empty and its last entry (`s.active`) is a genuine edge id. -/
theorem Inv.active_spec {s : KState} (h : Inv s) :
    s.UL.getLast? = some s.active ∧ s.active ∈ s.UL ∧ s.active < s.E.length := by
  have hne := h.wf.ne
  refine ⟨?_, h.wf.active_mem, h.wf.lt _ (by simp [h.wf.active_mem])⟩
  unfold active
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  simp

/-- Every edge id occurring in a boundary list is a valid index, so `edge` never returns its default. -/
theorem Inv.edge_no_default {s : KState} (h : Inv s)
    {e : ℕ} (he : e ∈ s.UL ++ s.UR ++ s.LR ++ s.LL) :
    ∃ hlt : e < s.E.length, s.edge e = s.E[e] :=
  ⟨h.wf.lt e he, edge_of_lt s (h.wf.lt e he)⟩

/-- All vertex ids stored in `E` are `< nv`. -/
theorem Inv.vertices_lt {s : KState} (h : Inv s) {e : ℕ} (he : e < s.E.length) :
    (s.edge e).tail < s.nv ∧ (s.edge e).head < s.nv := h.wf.edge_lt he

/-- In `stepFace`, the "old initial vertex" `uOld` is the tail of a genuine edge of `UL`
(the `headD 0` default of `consumed.headD 0` and the default of `edge` are not used). -/
theorem Inv.stepFace_uOld {s : KState} (h : Inv s) (x : ℕ) :
    ∃ c, c ∈ s.UL ∧ ∃ hc : c < s.E.length, fu s x = (s.E[c]).tail := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr h.wf.ne
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  have hc : s.UL[fj s x] < s.E.length := h.wf.lt (s.UL[fj s x])
    (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (List.getElem_mem _))))
  refine ⟨s.UL[fj s x], List.getElem_mem _, hc, ?_⟩
  unfold fu
  have := List.head?_drop (l := s.UL) (i := fj s x)
  have hh : (List.drop (fj s x) s.UL).headD 0 = s.UL[fj s x] := by
    simp [List.headD_eq_head?_getD, this, hjk]
  rw [hh, edge_of_lt s hc]

/-- The terminal vertex of the old active edge used by `stepFace` is a genuine record. -/
theorem Inv.stepFace_told {s : KState} (h : Inv s) :
    ∃ hc : s.active < s.E.length, ft s = (s.E[s.active]).head :=
  ⟨h.active_spec.2.2, by unfold ft; rw [edge_of_lt s h.active_spec.2.2]⟩

/-- The explicit, default-free form of the edge list produced by `stepFace`: the `getD` defaults
inside `stepFace` (on the vertex lists `chain` and `ls`) never fire. -/
theorem stepFace_E_default_free (s : KState) (x y : ℕ) :
    (s.stepFace x y).E = s.E ++ faceNR s.nv (fm s x) (fu s x) ++
      [faceLam s.nv (fm s x) y (fu s x) (ft s)] ++ faceMR (s.nv + fm s x) y (ft s) :=
  stepFace_E s x y

/-- Reachable states are well-formed and satisfy the invariant. -/
theorem runSteps_inv_and_wf (w : List Step) : Inv (runSteps w) ∧ (runSteps w).wf = true :=
  ⟨inv_runSteps w, wf_runSteps w⟩

end KState

end BipolarBusemann

end
