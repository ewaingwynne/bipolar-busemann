module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.KMapStep
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.KMSW.InvFace

/-!
# Same-start extension of stages (packet HREG-S1, part 1)

`SameStart s S`: the state `S` extends the state `s` of the same start by further steps.  The edge list only
grows, old edges keep their endpoints and never lose their present status, the number of vertices does not
decrease, and the list of faces is extended on the right.  One east or face step is a same-start extension
(`SameStart.stepEast`, `SameStart.stepFace`, `SameStart.step`), the relation is transitive, and so
`stageN ζ K` is extended by `stageN ζ (K + j)` (`sameStart_stageN`).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- same-start extension -/
structure SameStart (s S : KState) : Prop where
  lt : s.E.length ≤ S.E.length
  nv : s.nv ≤ S.nv
  tail : ∀ e < s.E.length, (S.edge e).tail = (s.edge e).tail
  head : ∀ e < s.E.length, (S.edge e).head = (s.edge e).head
  pres : ∀ e < s.E.length, (s.edge e).missing = false → (S.edge e).missing = false
  faces : s.faces <+: S.faces

theorem SameStart.refl (s : KState) : SameStart s s :=
  ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, List.prefix_refl _⟩

theorem SameStart.trans {s S T : KState} (h : SameStart s S) (h' : SameStart S T) : SameStart s T where
  lt := h.lt.trans h'.lt
  nv := h.nv.trans h'.nv
  tail e he := by rw [h'.tail e (lt_of_lt_of_le he h.lt), h.tail e he]
  head e he := by rw [h'.head e (lt_of_lt_of_le he h.lt), h.head e he]
  pres e he hm := h'.pres e (lt_of_lt_of_le he h.lt) (h.pres e he hm)
  faces := h.faces.trans h'.faces

/-- The vertex ids of the old darts are unchanged. -/
theorem SameStart.vt_eq {s S : KState} (h : SameStart s S) {d : ℕ} (hd : d < 2 * s.E.length) :
    S.vt d = s.vt d := by
  by_cases hpar : d % 2 = 0
  · simp only [vt, hpar, ite_true]; exact h.tail (d / 2) (by omega)
  · simp only [vt, hpar, ite_false]; exact h.head (d / 2) (by omega)

theorem SameStart.stepEast {s : KState} (hs : Good s) : SameStart s s.stepEast := by
  have hw := hs.inv.wf
  cases hUR : s.UR with
  | cons e UR' =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
    obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
    refine ⟨by rw [hlen], by rw [hnv], fun f _ => (hth f).1, fun f _ => (hth f).2, ?_, by rw [hfa]⟩
    intro f _ hm
    by_cases hfe : f = e
    · subst hfe; exact hem
    · rw [hmiss f hfe]; exact hm
  | nil =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
    have hold : ∀ f < s.E.length, s.stepEast.edge f = s.edge f :=
      fun f hf => by rw [edge_def, edge_def, hE, List.getElem?_append_left hf]
    refine ⟨by rw [hE]; simp, by rw [hnv]; omega, fun f hf => by rw [hold f hf],
      fun f hf => by rw [hold f hf], fun f hf hm => by rw [hold f hf]; exact hm, by rw [hfa]⟩

theorem SameStart.stepFace {s : KState} (_hs : Good s) (x y : ℕ) : SameStart s (s.stepFace x y) := by
  refine ⟨?_, ?_, fun f hf => by rw [face_old s x y hf], fun f hf => by rw [face_old s x y hf],
    fun f hf hm => by rw [face_old s x y hf]; exact hm, ?_⟩
  · rw [stepFace_E']; simp
  · rw [stepFace_nv]; omega
  · rw [stepFace_faces]; exact List.prefix_append _ _

theorem SameStart.step {s : KState} (hs : Good s) (t : Step) : SameStart s (s.step t) := by
  cases t with
  | east => exact SameStart.stepEast hs
  | face x y => exact SameStart.stepFace hs x y

theorem sameStart_stageN (ζ : ℕ → Step) (K j : ℕ) : SameStart (stageN ζ K) (stageN ζ (K + j)) := by
  induction j with
  | zero => exact SameStart.refl _
  | succ j ih =>
    have hg : Good (stageN ζ (K + j)) := by
      rw [stageN_eq_runSteps]; exact good_runSteps _
    exact ih.trans (SameStart.step hg (ζ (K + j)))

/-- `stage η a k` is extended by `stage η a k'` for `k ≤ k'`. -/
theorem sameStart_stage (η : ℤ → Step) (a : ℤ) {k k' : ℕ} (h : k ≤ k') :
    SameStart (stage η a k) (stage η a k') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact sameStart_stageN _ k j

end KState

end BipolarBusemann

end
