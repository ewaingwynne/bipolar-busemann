module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelGlue
public import BipolarBusemann.Internal.KMSW.QPaths
public import BipolarBusemann.Internal.Maps.FaceShapeCor

/-!
# Local structure of a `Q`-map at the active edge (packet K5b, part 1)

Generic facts for `M.IsQ` with `UL = U ++ [l]` (the active edge `l`): the cycle `formPerm` of the external list
agrees with `faceSucc`, the lists `UL`, `UR`, `LR` are `Nodup`, the dart after `l` on the external cycle, the
rotation `rot l = α a` for the dart `a` before `l`, and the structural facts of the case `missingize`:
`|UL| ≥ 2` and `l ∉ LR`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem formPerm_apply_of_cycle {φ : Equiv.Perm D} {l : List D} (h : IsCycleList φ l) {d : D}
    (hd : d ∈ l) : l.formPerm d = φ d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  rw [List.formPerm_apply_getElem l h.2.1 i hi, h.2.2 i hi]

theorem IsQ.outerList_nodup (h : M.IsQ) : M.outerList.Nodup := h.outer_cycle.2.1

theorem IsQ.UL_nodup (h : M.IsQ) : M.UL.Nodup := by
  have := h.outerList_nodup
  simp only [outerList, List.append_assoc, List.nodup_append] at this
  exact this.1

theorem IsQ.UR_nodup (h : M.IsQ) : M.UR.Nodup := by
  have := h.outerList_nodup
  simp only [outerList, List.append_assoc, List.nodup_append] at this
  exact this.2.1.1

theorem IsQ.mem_outer_of_UL (h : M.IsQ) {d : D} (hd : d ∈ M.UL) : d ∈ M.outerList := by
  simp [outerList, hd]

theorem IsQ.mem_outer_of_UR (h : M.IsQ) {d : D} (hd : d ∈ M.UR) : d ∈ M.outerList := by
  simp [outerList, hd]

theorem IsQ.mem_outer_of_LR (h : M.IsQ) {d : D} (hd : d ∈ M.LR) :
    M.B.toCombinatorialMap.edgeInv d ∈ M.outerList := by
  simp only [outerList, List.mem_append, List.mem_map, List.mem_reverse]
  exact Or.inl (Or.inr ⟨d, hd, rfl⟩)

/-- The dart `α l` and the dart `l` are never both forward. -/
theorem IsQ.tail_edgeInv_iff (h : M.IsQ) (d : D) :
    M.B.tail (M.B.toCombinatorialMap.edgeInv d) ↔ ¬ M.B.tail d :=
  FaceShape.tail_edgeInv h.noMissing d

theorem exists_UL_last (h : M.IsQ) : ∃ U l, M.UL = U ++ [l] := by
  rcases List.eq_nil_or_concat M.UL with h0 | ⟨U, l, h0⟩
  · exact absurd h0 h.ul_ne
  · exact ⟨U, l, by simpa using h0⟩

/-- The dart before the active edge on the external cycle. -/
theorem IsQ.phi_UL_last (h : M.IsQ) {U : List D} {a l : D} (hUL : M.UL = U ++ [a, l]) :
    M.B.toCombinatorialMap.faceSucc a = l := by
  have hch := (isCycleList_iff.mp h.outer_cycle).2.2
  have h1 : M.outerList = U ++ a :: l :: (M.UR ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
      M.LL.reverse.map M.B.toCombinatorialMap.edgeInv) := by
    simp [outerList, hUL]
  exact CycChain.apply_of_cons hch h1

/-- `rot l = α a` for the dart `a` before `l`. -/
theorem IsQ.rot_UL_last (h : M.IsQ) {U : List D} {a l : D} (hUL : M.UL = U ++ [a, l]) :
    M.B.toCombinatorialMap.rot l = M.B.toCombinatorialMap.edgeInv a := by
  have := h.phi_UL_last hUL
  rw [← this, FaceShape.phi_apply]
  simp

/-- Nothing but the tail of an out-dart at a sink. -/
theorem IsQ.not_tail_of_sink (h : M.IsQ) {t : MapVertex M.B} (ht : FaceShape.IsSnk M.B t) {d : D}
    (hd : M.B.tail d) : dartTailVertex M.B d ≠ t := by
  intro he
  apply ht
  exact ⟨dartHeadVertex M.B d, he ▸ FaceShape.step_of_tail h.noMissing hd⟩

/-- `UL` has at least two elements when the dart `φ (α l)` is not forward. -/
theorem IsQ.U_ne_nil_of_not_face (h : M.IsQ) {U : List D} {l : D} (hUL : M.UL = U ++ [l])
    (hnf : ¬ M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l))) :
    U ≠ [] := by
  rintro rfl
  obtain ⟨u, hu, -, hl⟩ := h.source
  have := hl l (by simp [hUL])
  apply hnf
  apply FaceShape.source_tail_phi_edgeInv (fsHyp_of_isQ h)
  rw [this]; exact hu

/-- In the case `missingize` (not pendant) the active edge does not belong to `LR`. -/
theorem IsQ.not_mem_LR_of_not_pendant (h : M.IsQ) (hLL : M.LL = []) {U : List D} {l : D}
    (hUL : M.UL = U ++ [l])
    (hnp : M.B.toCombinatorialMap.faceSucc l ≠ M.B.toCombinatorialMap.edgeInv l) : l ∉ M.LR := by
  intro hl
  obtain ⟨L1, L2, hLR⟩ := List.append_of_mem hl
  obtain ⟨t, ht, -, hsink⟩ := h.sink
  have hup := h.chain_upper
  have hlow := h.chain_lower
  rw [hLL, List.nil_append] at hlow
  rcases L2 with _ | ⟨m, L2'⟩
  · -- `l` is the last element of `LR`
    have hLRl : M.LR.getLast? = some l := by rw [hLR]; simp
    have hUL' : (M.UL ++ M.UR).getLast? = some l ∨ ∃ u0 R, M.UR = u0 :: R := by
      cases hUR : M.UR with
      | nil => left; simp [hUL]
      | cons u0 R => right; exact ⟨u0, R, rfl⟩
    rcases hUL' with hl' | ⟨u0, R, hUR⟩
    · -- `UR = []`: `φ l = α l`
      have hUR : M.UR = [] := by
        by_contra hne
        obtain ⟨u0, R, hUR⟩ := List.exists_cons_of_ne_nil hne
        have h1 := hup
        rw [hUL, hUR, List.append_assoc] at h1
        have h2 := h1.infix (l₁ := [l, u0]) ⟨U, R, by simp⟩
        simp only [List.isChain_pair] at h2
        have h3 := h.lower_end (d := l) (d' := l) (by rw [hLL, List.nil_append]; exact hLRl) hl'
        have h4 := hsink l hl'
        have h5 : dartTailVertex M.B u0 = t := by rw [← h2, h3, h4]
        exact h.not_tail_of_sink ht (h.fwd u0 (by simp [hUR])) h5
      have hch := (isCycleList_iff.mp h.outer_cycle).2.2
      have h1 : M.outerList = U ++ l :: M.B.toCombinatorialMap.edgeInv l ::
          ((L1.reverse.map M.B.toCombinatorialMap.edgeInv) ++
            M.LL.reverse.map M.B.toCombinatorialMap.edgeInv) := by
        simp [outerList, hUL, hUR, hLR]
      exact hnp (CycChain.apply_of_cons hch h1)
    · -- `UR = u0 :: R`: the head of `l` is the sink and `u0` leaves it
      have h1 := hup
      rw [hUL, hUR, List.append_assoc] at h1
      have h2 := h1.infix (l₁ := [l, u0]) ⟨U, R, by simp⟩
      simp only [List.isChain_pair] at h2
      have h3 := h.lower_end (d := l) (d' := (M.UL ++ M.UR).getLast?.getD l)
        (by rw [hLL, List.nil_append]; exact hLRl) (by
          cases hR : (M.UL ++ M.UR).getLast? with
          | none => simp [hUL, hUR] at hR
          | some z => simp)
      have hz : (M.UL ++ M.UR).getLast? = some ((M.UL ++ M.UR).getLast?.getD l) := by
        cases hR : (M.UL ++ M.UR).getLast? with
        | none => simp [hUL, hUR] at hR
        | some z => simp
      have h4 := hsink _ hz
      have h5 : dartTailVertex M.B u0 = t := by rw [← h2, h3, h4]
      exact h.not_tail_of_sink ht (h.fwd u0 (by simp [hUR])) h5
  · -- `l` is followed by `m` in `LR`
    have h1 := hlow
    rw [hLR] at h1
    have h2 := h1.infix (l₁ := [l, m]) ⟨L1, L2', by simp⟩
    simp only [List.isChain_pair] at h2
    have hm : M.B.tail m := h.fwd m (by simp [hLR])
    rcases (show M.UR = [] ∨ ∃ u0 R, M.UR = u0 :: R by
      cases hUR : M.UR with
      | nil => exact Or.inl rfl
      | cons u0 R => exact Or.inr ⟨u0, R, rfl⟩) with hUR | ⟨u0, R, hUR⟩
    · have h4 := hsink l (by simp [hUL, hUR])
      exact h.not_tail_of_sink ht hm (by rw [← h2, h4])
    · have h1 := hup
      rw [hUL, hUR, List.append_assoc] at h1
      have h3 := h1.infix (l₁ := [l, u0]) ⟨U, R, by simp⟩
      simp only [List.isChain_pair] at h3
      have h5 : dartTailVertex M.B m = dartTailVertex M.B u0 := by rw [← h2, h3]
      have h6 := h.p3_ur u0 (by simp [hUR]) m hm h5
      have h7 := h.disj.2 u0 (by simp [hUR])
      exact h7.2 (by rw [← h6, hLR]; simp)

end QMap

end BipolarBusemann

end
