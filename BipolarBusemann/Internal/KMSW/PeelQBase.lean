module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQPend
public import BipolarBusemann.Internal.KMSW.PeelQMissGlue
public import BipolarBusemann.Internal.KMSW.QCone

/-!
# The base case `present = 1` (packet K5b, deliverable 5)

A marked map of `Q1` with exactly one present edge is a single edge (`UL = LR = [l]`, `UR = LL = []`, the dart
type is `{l, α l}`); two such maps are isomorphic, in particular to `kmapQ KState.init`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u v

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem list_eq_of_all_eq {X : Type*} {L : List X} {l : X} (hnd : L.Nodup) (h : ∀ x ∈ L, x = l) :
    L = [] ∨ L = [l] := by
  cases L with
  | nil => exact Or.inl rfl
  | cons x L' =>
    right
    have hx := h x (by simp)
    cases L' with
    | nil => simp [hx]
    | cons y L'' =>
      exfalso
      have hy := h y (by simp)
      have := (List.nodup_cons.mp hnd).1
      exact this (by simp [hx, hy])

theorem IsQ.not_miss_of_fwd (h : M.IsQ) {d : D} (hd : M.B.tail d)
    (hm : d ∈ M.UL ∨ d ∈ M.LR) : ¬ M.miss d := by
  intro hmiss
  rcases (h.miss_iff d).mp hmiss with h1 | h1 | h1 | h1
  · rcases hm with hm | hm
    · exact (h.disj.2 d (by simp [h1])).1 hm
    · exact (h.disj.2 d (by simp [h1])).2 hm
  · rcases hm with hm | hm
    · exact (h.disj.2 d (by simp [h1])).1 hm
    · exact (h.disj.2 d (by simp [h1])).2 hm
  · exact (h.tail_edgeInv_iff d).mp (h.fwd _ (by simp [h1])) hd
  · exact (h.tail_edgeInv_iff d).mp (h.fwd _ (by simp [h1])) hd

/-- The shape of a `Q1` map with one present edge. -/
theorem IsQ.single_edge (h : M.IsQ) (hLL : M.LL = []) (hp : M.present = 1) :
    ∃ l, M.UL = [l] ∧ M.UR = [] ∧ M.LR = [l] ∧ (∀ d, d = l ∨ d = M.B.toCombinatorialMap.edgeInv l) ∧
      M.B.tail l ∧ M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l ∧
      M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l) = l ∧
      ¬ M.miss l ∧ ¬ M.miss (M.B.toCombinatorialMap.edgeInv l) := by
  classical
  obtain ⟨U, l, hU⟩ := exists_UL_last h
  have hfl : M.B.tail l := h.fwd l (by simp [hU])
  have hone : ∀ x y : D, M.B.tail x → ¬ M.miss x → M.B.tail y → ¬ M.miss y → x = y := by
    intro x y hx hmx hy hmy
    have hc : (Finset.univ.filter fun d => M.B.tail d ∧ ¬ M.miss d).card ≤ 1 := by
      have := hp; unfold present at this; omega
    exact Finset.card_le_one.mp hc x (by simp [hx, hmx]) y (by simp [hy, hmy])
  have hUL1 : M.UL = [l] := by
    rcases list_eq_of_all_eq (l := l) h.UL_nodup (fun x hx =>
      hone x l (h.fwd x (by simp [hx])) (h.not_miss_of_fwd (h.fwd x (by simp [hx])) (Or.inl hx)) hfl
        (h.not_miss_of_fwd hfl (Or.inl (by simp [hU])))) with h0 | h0
    · exact absurd h0 h.ul_ne
    · exact h0
  have hLR1 : M.LR = [l] := by
    have hnd : M.LR.Nodup := by
      have h0 := h.outerList_nodup
      have h3 : (M.LR.reverse.map M.B.toCombinatorialMap.edgeInv).Nodup := by
        refine List.Nodup.sublist ?_ h0
        simp only [outerList]
        exact (List.sublist_append_right (M.UL ++ M.UR) _).trans (List.sublist_append_left _ _)
      exact List.nodup_reverse.mp ((List.nodup_map_iff M.B.toCombinatorialMap.edgeInv.injective).mp h3)
    rcases list_eq_of_all_eq (l := l) hnd (fun x hx =>
      hone x l (h.fwd x (by simp [hx])) (h.not_miss_of_fwd (h.fwd x (by simp [hx])) (Or.inr hx)) hfl
        (h.not_miss_of_fwd hfl (Or.inl (by simp [hU])))) with h0 | h0
    · exact absurd h0 h.lr_ne
    · exact h0
  have hUR : M.UR = [] := by
    by_contra hne
    obtain ⟨u0, R, hUR⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨t, ht, -, hsink⟩ := h.sink
    have hup := h.chain_upper
    rw [hUL1, hUR] at hup
    have h2 := hup.infix (l₁ := [l, u0]) ⟨[], R, by simp⟩
    simp only [List.isChain_pair] at h2
    obtain ⟨z, hz⟩ : ∃ z, (M.UL ++ M.UR).getLast? = some z := by
      cases hh : (M.UL ++ M.UR).getLast? with
      | none => simp [hUL1, hUR] at hh
      | some z => exact ⟨z, rfl⟩
    have h3 := h.lower_end (d := l) (d' := z) (by rw [hLL, hLR1]; simp) hz
    have h4 := hsink z hz
    exact h.not_tail_of_sink ht (h.fwd u0 (by simp [hUR])) (by rw [← h2, h3, h4])
  have hch := (isCycleList_iff.mp h.outer_cycle).2.2
  have h1 : M.outerList = [] ++ l :: M.B.toCombinatorialMap.edgeInv l :: [] := by
    simp [outerList, hUL1, hUR, hLR1, hLL]
  have e1 : M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l :=
    CycChain.apply_of_cons hch h1
  have e2 : M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l) = l :=
    h.outer_cycle.wrap (a := l) (z := M.B.toCombinatorialMap.edgeInv l) (by rw [h1]; rfl) (by rw [h1]; rfl)
  have r1 : M.B.toCombinatorialMap.rot l = l := by
    rw [FaceShape.phi_apply, M.B.toCombinatorialMap.edgeInv_invol] at e2
    have := congrArg M.B.toCombinatorialMap.rot e2
    simpa using this.symm
  have r2 : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv l) =
      M.B.toCombinatorialMap.edgeInv l := by
    rw [FaceShape.phi_apply] at e1
    have := congrArg M.B.toCombinatorialMap.rot e1
    simpa using this.symm
  refine ⟨l, hUL1, hUR, hLR1, h.eq_of_single r1 r2, hfl, e1, e2,
    h.not_miss_of_fwd hfl (Or.inl (by simp [hU])), ?_⟩
  intro hm
  rcases (h.miss_iff _).mp hm with h1 | h1 | h1 | h1
  · rw [hUR] at h1; simp at h1
  · rw [hLL] at h1; simp at h1
  · rw [hUR] at h1; simp at h1
  · rw [hLL] at h1; simp at h1

theorem single_iso {E : Type v} [Fintype E] [DecidableEq E] {N : QMap E} (hM : M.IsQ) (hMLL : M.LL = [])
    (hMp : M.present = 1) (hN : N.IsQ) (hNLL : N.LL = []) (hNp : N.present = 1) :
    Nonempty (QIso M N) := by
  obtain ⟨l, hUL, hUR, hLR, hall, hfl, hφ1, hφ2, hm1, hm2⟩ := hM.single_edge hMLL hMp
  obtain ⟨l', hUL', hUR', hLR', hall', hfl', hφ1', hφ2', hm1', hm2'⟩ := hN.single_edge hNLL hNp
  have hne : M.B.toCombinatorialMap.edgeInv l ≠ l := M.B.toCombinatorialMap.edgeInv_ne l
  have hne' : N.B.toCombinatorialMap.edgeInv l' ≠ l' := N.B.toCombinatorialMap.edgeInv_ne l'
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  have hα' := N.B.toCombinatorialMap.edgeInv_invol
  let f : D → E := fun d => if d = l then l' else N.B.toCombinatorialMap.edgeInv l'
  let g : E → D := fun e => if e = l' then l else M.B.toCombinatorialMap.edgeInv l
  have hfl1 : f l = l' := by simp [f]
  have hfl2 : f (M.B.toCombinatorialMap.edgeInv l) = N.B.toCombinatorialMap.edgeInv l' := by simp [f, hne]
  let e : D ≃ E :=
    { toFun := f
      invFun := g
      left_inv := fun d => by
        rcases hall d with rfl | rfl
        · simp [f, g]
        · simp [f, g, hne, hne']
      right_inv := fun d => by
        rcases hall' d with rfl | rfl
        · simp [f, g]
        · simp [f, g, hne, hne'] }
  have he1 : e l = l' := hfl1
  have he2 : e (M.B.toCombinatorialMap.edgeInv l) = N.B.toCombinatorialMap.edgeInv l' := hfl2
  refine ⟨
    { e := e
      edgeInv_comm := fun d => ?_
      phi_comm := fun d => ?_
      tail_iff := fun d => ?_
      miss_iff := fun d => ?_
      UL_eq := ?_
      UR_eq := ?_
      LR_eq := ?_
      LL_eq := ?_ }⟩
  · rcases hall d with rfl | rfl
    · rw [he2, he1]
    · rw [hα, he1, he2, hα']
  · rcases hall d with rfl | rfl
    · rw [hφ1, he2, he1, hφ1']
    · rw [hφ2, he1, he2, hφ2']
  · rcases hall d with rfl | rfl
    · rw [he1]; exact ⟨fun _ => hfl, fun _ => hfl'⟩
    · rw [he2]
      exact ⟨fun hh => absurd hfl' ((hN.tail_edgeInv_iff l').mp hh),
        fun hh => absurd hfl ((hM.tail_edgeInv_iff l).mp hh)⟩
  · rcases hall d with rfl | rfl
    · rw [he1]; exact ⟨fun hh => absurd hh hm1', fun hh => absurd hh hm1⟩
    · rw [he2]; exact ⟨fun hh => absurd hh hm2', fun hh => absurd hh hm2⟩
  · rw [hUL, hUL']; simp [e, hfl1]
  · rw [hUR, hUR']; simp
  · rw [hLR, hLR']; simp [e, hfl1]
  · rw [hMLL, hNLL]; simp

end QMap

namespace KState

/-- **Deliverable 5**: the base case of the surjectivity induction. -/
theorem base_case {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} (h : M.IsQ1) (hp : M.present = 1) :
    Nonempty (QMap.QIso (kmapQ KState.init Good.init) M) := by
  have hQ := isQ_kmapQ_init
  have hLL : (kmapQ KState.init Good.init).LL = [] := rfl
  have hpi : (kmapQ KState.init Good.init).present = 1 := by
    classical
    unfold QMap.present
    rw [Finset.card_eq_one]
    refine ⟨⟨0, by decide⟩, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases d with ⟨d, hd⟩
    have hd2 : d < 2 := hd
    interval_cases d
    · simp [kmapQ, kmapB, kmap, KState.init]
    · simp [kmapQ, kmapB, kmap, KState.init]
  exact QMap.single_iso hQ hLL hpi h.1 h.2 hp

end KState

end BipolarBusemann

end
