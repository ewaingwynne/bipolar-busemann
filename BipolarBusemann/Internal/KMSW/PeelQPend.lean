module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQGen

/-!
# The case `pendant` of `peel` (packet K5b, part 4): shape and well-formedness of the plan

If `φ l = α l`, the head of the active edge `l` has degree one.  For `IsQ M` with `LL = []` and `2 ≤ present M`
we show `UR = []`, `UL = U'' ++ [a, l]`, `LR = L'' ++ [b, l]` and that the plan deletes exactly the darts `l`,
`α l` from the external cycle (`Plan.OK`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- A map in which the two darts of an edge are rotation-fixed has only that edge. -/
theorem IsQ.eq_of_single (h : M.IsQ) {l : D}
    (h1 : M.B.toCombinatorialMap.rot l = l)
    (h2 : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv l) = M.B.toCombinatorialMap.edgeInv l)
    (d : D) : d = l ∨ d = M.B.toCombinatorialMap.edgeInv l := by
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  have hconn := h.planar.1 l d
  have key : ∀ {x y : D}, (x = l ∨ x = M.B.toCombinatorialMap.edgeInv l) →
      (y = M.B.toCombinatorialMap.rot x ∨ y = M.B.toCombinatorialMap.rot.symm x ∨
        y = M.B.toCombinatorialMap.edgeInv x ∨ y = M.B.toCombinatorialMap.edgeInv.symm x) →
      (y = l ∨ y = M.B.toCombinatorialMap.edgeInv l) := by
    intro x y hx hy
    have hs : M.B.toCombinatorialMap.edgeInv.symm = M.B.toCombinatorialMap.edgeInv := by
      ext z; simp only [Equiv.symm_apply_eq]; exact (hα z).symm
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl | rfl | rfl
      · left; exact h1
      · left; rw [Equiv.symm_apply_eq]; exact h1.symm
      · right; rfl
      · right; rw [hs]
    · rcases hy with rfl | rfl | rfl | rfl
      · right; exact h2
      · right; rw [Equiv.symm_apply_eq]; exact h2.symm
      · left; exact hα l
      · left; rw [hs]; exact hα l
  induction hconn with
  | refl => left; rfl
  | tail _ hy ih => exact key ih hy

theorem IsQ.present_le_one_of_single (h : M.IsQ) {l : D} (hl : M.B.tail l)
    (h1 : M.B.toCombinatorialMap.rot l = l)
    (h2 : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv l) = M.B.toCombinatorialMap.edgeInv l) :
    M.present ≤ 1 := by
  classical
  unfold present
  have : (Finset.univ.filter fun d => M.B.tail d ∧ ¬ M.miss d) ⊆ {l} := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases h.eq_of_single h1 h2 d with rfl | rfl
    · simp
    · exact absurd hl ((h.tail_edgeInv_iff l).mp hd.1)
  exact (Finset.card_le_card this).trans (by simp)

/-- No forward dart ends at the source. -/
theorem IsQ.not_head_source (h : M.IsQ) {u : MapVertex M.B} (hu : FaceShape.IsSrc M.B u) {d : D}
    (hd : M.B.tail d) : dartHeadVertex M.B d ≠ u := by
  intro he
  apply hu
  exact ⟨dartTailVertex M.B d, he ▸ FaceShape.step_of_tail h.noMissing hd⟩

/-- **Shape of the pendant case.** -/
theorem IsQ.pendant_shape (h : M.IsQ) (hLL : M.LL = []) {U : List D} {l : D} (hUL : M.UL = U ++ [l])
    (hp : M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l)
    (h2 : 2 ≤ M.present) :
    ∃ U'' a L'' b, M.UL = U'' ++ [a, l] ∧ M.UR = [] ∧ M.LR = L'' ++ [b, l] := by
  have hch := (isCycleList_iff.mp h.outer_cycle).2.2
  have hfl : M.B.tail l := h.fwd l (by simp [hUL])
  have hnt : ¬ M.B.tail (M.B.toCombinatorialMap.edgeInv l) := fun hh => (h.tail_edgeInv_iff l).mp hh hfl
  have hUR : M.UR = [] := by
    by_contra hne
    obtain ⟨u0, R, hUR⟩ := List.exists_cons_of_ne_nil hne
    have h1 : M.outerList = U ++ l :: u0 :: (R ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ++
        M.LL.reverse.map M.B.toCombinatorialMap.edgeInv) := by simp [outerList, hUL, hUR]
    have := CycChain.apply_of_cons hch h1
    rw [hp] at this
    exact hnt (this ▸ h.fwd u0 (by simp [hUR]))
  obtain ⟨L1, q, hLR⟩ : ∃ L1 q, M.LR = L1 ++ [q] := by
    rcases List.eq_nil_or_concat M.LR with h0 | ⟨L1, q, h0⟩
    · exact absurd h0 h.lr_ne
    · exact ⟨L1, q, by simpa using h0⟩
  have h1 : M.outerList = U ++ l :: M.B.toCombinatorialMap.edgeInv q ::
      (L1.reverse.map M.B.toCombinatorialMap.edgeInv) := by simp [outerList, hUL, hUR, hLR, hLL]
  have hql : q = l := by
    have := CycChain.apply_of_cons hch h1
    rw [hp] at this
    exact (M.B.toCombinatorialMap.edgeInv.injective this).symm
  subst hql
  obtain ⟨u, hu, -, hsrc⟩ := h.source
  have hlow := h.chain_lower
  have hup := h.chain_upper
  rw [hLL, List.nil_append, hLR] at hlow
  rw [hUR, List.append_nil, hUL] at hup
  rcases List.eq_nil_or_concat U with hU0 | ⟨U'', a, hU0⟩
  · subst hU0
    rcases List.eq_nil_or_concat L1 with hL0 | ⟨L'', b, hL0⟩
    · subst hL0
      exfalso
      have hwrap := h.outer_cycle.wrap (a := q) (z := M.B.toCombinatorialMap.edgeInv q)
        (by simp [outerList, hUL, hUR, hLR, hLL]) (by simp [outerList, hUL, hUR, hLR, hLL])
      have e1 : M.B.toCombinatorialMap.rot q = q := by
        have := hwrap
        rw [FaceShape.phi_apply, M.B.toCombinatorialMap.edgeInv_invol] at this
        have := congrArg M.B.toCombinatorialMap.rot this
        simpa using this.symm
      have e2 : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv q) =
          M.B.toCombinatorialMap.edgeInv q := by
        have := hp
        rw [FaceShape.phi_apply] at this
        have := congrArg M.B.toCombinatorialMap.rot this
        simpa using this.symm
      have := h.present_le_one_of_single hfl e1 e2
      omega
    · exfalso
      rw [hL0] at hlow hLR
      simp only [List.concat_eq_append] at hlow hLR
      have hc := hlow.infix (l₁ := [b, q]) ⟨L'', [], by simp⟩
      simp only [List.isChain_pair] at hc
      have e1 : dartTailVertex M.B q = u := hsrc q (by simp [hUL])
      exact h.not_head_source hu (h.fwd b (by simp [hLR])) (by rw [hc, e1])
  · rcases List.eq_nil_or_concat L1 with hL0 | ⟨L'', b, hL0⟩
    · subst hL0
      exfalso
      rw [hU0] at hUL hup
      simp only [List.concat_eq_append] at hUL hup
      have hc := hup.infix (l₁ := [a, q]) ⟨U'', [], by simp⟩
      simp only [List.isChain_pair] at hc
      obtain ⟨d', hd'⟩ : ∃ d', M.UL.head? = some d' := by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil h.ul_ne
        exact ⟨x, by rw [hx]; rfl⟩
      have e1 : dartTailVertex M.B q = dartTailVertex M.B d' :=
        h.lower_start (d := q) (d' := d') (by rw [hLL, hLR]; simp) hd'
      have e2 : dartTailVertex M.B d' = u := hsrc d' hd'
      exact h.not_head_source hu (h.fwd a (by simp [hUL])) (by rw [hc, e1, e2])
    · exact ⟨U'', a, L'', b, by rw [hUL, hU0]; simp, hUR, by rw [hLR, hL0]; simp⟩

theorem peelCaseAt_eq_pendant_iff (M : QMap D) (l : D) :
    peelCaseAt M l = .pendant ↔ M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l := by
  unfold peelCaseAt
  split_ifs with h1 h2 <;> simp [h1]

theorem planAt_pendant {l : D} (hc : peelCaseAt M l = .pendant) :
    planAt M l = ⟨.east, [l], M.miss, M.UL.dropLast, M.UR, M.LR.dropLast, M.LL⟩ := by
  unfold planAt; rw [hc]

theorem ok_pendant (h : M.IsQ) (hLL : M.LL = []) {l : D} (hUL : M.UL.getLast? = some l)
    (hc : peelCaseAt M l = .pendant) (h2 : 2 ≤ M.present) : (planAt M l).OK M := by
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hUL
  obtain ⟨U'', a, L'', b, hUL2, hUR, hLR⟩ :=
    h.pendant_shape hLL hU ((peelCaseAt_eq_pendant_iff M l).mp hc) h2
  have hno : (planAt M l).newOuter M = (U'' ++ [a]) ++ (b :: L''.reverse).map M.B.toCombinatorialMap.edgeInv := by
    rw [planAt_pendant hc]
    simp [Plan.newOuter, hUL2, hUR, hLR, hLL]
  have hinv : ∀ d, M.B.toCombinatorialMap.faceSucc d ∈ M.outerList ↔ d ∈ M.outerList :=
    fun d => ⟨fun hd => h.outer_cycle.mem_of_succ_mem hd, fun hd => h.outer_cycle.succ_mem hd⟩
  refine Plan.ok_of_cover h.noMissing M.outerList h.outerList_nodup hinv ?_ ?_
  · rw [hno, planAt_pendant hc, List.perm_iff_count]
    intro x
    simp only [outerList, hUL2, hUR, hLR, hLL, List.count_append, List.map_append, List.reverse_append,
      List.map_cons, List.reverse_cons, List.count_cons, List.count_nil, List.count_reverse, List.map_reverse,
      List.map_nil, List.reverse_nil, List.map_singleton, List.reverse_singleton, List.count_singleton',
      List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
    omega
  · rw [hno]; simp

end QMap

end BipolarBusemann

end
