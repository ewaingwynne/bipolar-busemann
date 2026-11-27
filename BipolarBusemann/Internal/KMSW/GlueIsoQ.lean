module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueIso

/-!
# Transport of the marked-map class along `QIso` (packet K4b, deliverable 1), part 2

`QIso.isQ`: a `QIso` transports `IsQ`, provided the target `N` is a *completed* marked map in the sense
of `QMap.IsStd` (no `B.missing` and `B.outer` on the external face); `QIso` carries no data about `B.missing`
and `B.outer`, so these two facts cannot be derived and every marked map built in this project satisfies
them by construction (`kmapQ`, `glue`).  Also `IsQ1`, `IsFinal`, `present` and the list lengths.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- The two facts about `B.missing` and `B.outer` that `QIso` does not transport: a marked map is
*standard* if its completed map has no missing edges and the marked dart is on the external cycle. -/
def IsStd (M : QMap D) : Prop := (∀ d, ¬ M.B.missing d) ∧ M.B.outer ∈ M.outerList

theorem IsQ.isStd {M : QMap D} (h : M.IsQ) : M.IsStd := ⟨h.noMissing, h.outer_mem⟩

namespace QIso

variable {M : QMap D} {N : QMap E} (I : QIso M N)
include I

theorem outerList_eq : N.outerList = M.outerList.map I.e := by
  simp [outerList, I.UL_eq, I.UR_eq, I.LR_eq, I.LL_eq, List.map_reverse, List.map_map,
    Function.comp_def, I.edgeInv_comm]

theorem length_UL : N.UL.length = M.UL.length := by rw [I.UL_eq]; simp
theorem length_UR : N.UR.length = M.UR.length := by rw [I.UR_eq]; simp
theorem length_LR : N.LR.length = M.LR.length := by rw [I.LR_eq]; simp
theorem length_LL : N.LL.length = M.LL.length := by rw [I.LL_eq]; simp

theorem UR_eq_nil : N.UR = [] ↔ M.UR = [] := by rw [I.UR_eq]; simp
theorem LL_eq_nil : N.LL = [] ↔ M.LL = [] := by rw [I.LL_eq]; simp

theorem mem_UL (d : D) : I.e d ∈ N.UL ↔ d ∈ M.UL := by rw [I.UL_eq]; simp
theorem mem_UR (d : D) : I.e d ∈ N.UR ↔ d ∈ M.UR := by rw [I.UR_eq]; simp
theorem mem_LR (d : D) : I.e d ∈ N.LR ↔ d ∈ M.LR := by rw [I.LR_eq]; simp
theorem mem_LL (d : D) : I.e d ∈ N.LL ↔ d ∈ M.LL := by rw [I.LL_eq]; simp

theorem isCycleList (l : List D) (h : IsCycleList M.B.toCombinatorialMap.faceSucc l) :
    IsCycleList N.B.toCombinatorialMap.faceSucc (l.map I.e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, h2.map I.e.injective, fun i hi => ?_⟩
  simp only [List.length_map] at hi ⊢
  simp only [List.getElem_map]
  rw [← I.phi_comm, h3 i hi]

/-- The transport theorem: `IsQ` is invariant under `QIso` onto a standard marked map. -/
theorem isQ (hN : N.IsStd) (h : M.IsQ) : N.IsQ := by
  have hM := h.noMissing
  have hNm := hN.1
  refine ⟨hNm, I.isPlanar h.planar, I.isAcyclic hM hNm h.acyclic, ?_, ?_, ?_, ?_, ?_, ?_, hN.2, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨u, hu, hu', hu''⟩ := h.source
    refine ⟨I.vtx u, (I.isSrc_iff hM hNm u).mpr hu, fun w hw => ?_, fun d hd => ?_⟩
    · have := hu' (I.vtx.symm w) (by
        have := (I.isSrc_iff hM hNm (I.vtx.symm w)).mp (by simpa using hw)
        exact this)
      rw [← this]; simp
    · rw [I.UL_eq] at hd
      cases hl : M.UL with
      | nil => simp [hl] at hd
      | cons a l =>
        rw [hl] at hd
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hd
        subst hd
        rw [← I.vtx_tail, hu'' a (by simp [hl])]
  · obtain ⟨u, hu, hu', hu''⟩ := h.sink
    refine ⟨I.vtx u, (I.isSnk_iff hM hNm u).mpr hu, fun w hw => ?_, fun d hd => ?_⟩
    · have := hu' (I.vtx.symm w) (by
        have := (I.isSnk_iff hM hNm (I.vtx.symm w)).mp (by simpa using hw)
        exact this)
      rw [← this]; simp
    · rw [I.UL_eq, I.UR_eq, ← List.map_append, List.getLast?_map] at hd
      cases hl : (M.UL ++ M.UR).getLast? with
      | none => simp [hl] at hd
      | some a =>
        rw [hl] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        subst hd
        rw [← I.vtx_head, hu'' a hl]
  · intro d hd
    obtain ⟨d, rfl⟩ := I.e.surjective d
    rw [I.tail_iff]
    apply h.fwd
    simp only [I.UL_eq, I.UR_eq, I.LR_eq, I.LL_eq, ← List.map_append] at hd
    simpa using hd
  · rw [I.UL_eq]; simpa using h.ul_ne
  · rw [I.LR_eq]; simpa using h.lr_ne
  · rw [I.outerList_eq]; exact I.isCycleList _ h.outer_cycle
  · simp only [I.UR_eq, I.LL_eq, I.UL_eq, I.LR_eq, ← List.map_append]
    refine ⟨h.disj.1.map I.e.injective, fun d hd => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have := h.disj.2 x hx
    simp only [List.mem_map, I.e.injective.eq_iff, exists_eq_right]
    exact this
  · intro d'
    obtain ⟨d, rfl⟩ := I.e.surjective d'
    rw [I.miss_iff, h.miss_iff, ← I.edgeInv_comm, mem_UR, mem_LL, mem_UR, mem_LL]
  · intro d hd d' ht hv
    obtain ⟨d, rfl⟩ := I.e.surjective d
    obtain ⟨d', rfl⟩ := I.e.surjective d'
    rw [I.UR_eq] at hd
    obtain ⟨x, hx, hxd⟩ := List.mem_map.mp hd
    have hxd' := I.e.injective hxd
    subst hxd'
    rw [← I.vtx_tail, ← I.vtx_tail, I.vtx.injective.eq_iff] at hv
    rw [I.e.injective.eq_iff]
    exact h.p3_ur _ hx _ ((I.tail_iff _).mp ht) hv
  · intro d hd d' ht hv
    obtain ⟨d, rfl⟩ := I.e.surjective d
    obtain ⟨d', rfl⟩ := I.e.surjective d'
    rw [I.LL_eq] at hd
    obtain ⟨x, hx, hxd⟩ := List.mem_map.mp hd
    have hxd' := I.e.injective hxd
    subst hxd'
    rw [← I.vtx_head, ← I.vtx_head, I.vtx.injective.eq_iff] at hv
    rw [I.e.injective.eq_iff]
    exact h.p3_ll _ hx _ ((I.tail_iff _).mp ht) hv

theorem isQ1 (hN : N.IsStd) (h : M.IsQ1) : N.IsQ1 :=
  ⟨I.isQ hN h.1, I.LL_eq_nil.mpr h.2⟩

theorem isFinal (hN : N.IsStd) (h : M.IsFinal) : N.IsFinal :=
  ⟨I.isQ hN h.1, I.UR_eq_nil.mpr h.2.1, I.LL_eq_nil.mpr h.2.2⟩

theorem present_eq : N.present = M.present := by
  classical
  unfold present
  apply Finset.card_bij (fun d _ => I.e.symm d)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    constructor
    · rw [← I.tail_iff, Equiv.apply_symm_apply]; exact hd.1
    · rw [← I.miss_iff, Equiv.apply_symm_apply]; exact hd.2
  · intro a _ b _ h; exact I.e.symm.injective h
  · intro d hd
    refine ⟨I.e d, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨(I.tail_iff d).mpr hd.1, fun h => hd.2 ((I.miss_iff d).mp h)⟩

end QIso

end QMap

end BipolarBusemann

end
