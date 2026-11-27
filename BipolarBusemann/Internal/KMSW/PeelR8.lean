module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR7

/-!
# The pendant case of `peel_isQ1`: `IsQ` of the peeled map (packet K5c, part 8)

`PendHyp.mkMap_isQ`: the peeled map of `pendPlan` is in `Q`, standard, with `LL = []`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {l a b : D} {U L : List D}

theorem mem_val_of_mem_liftKept {P : Plan D} {l : List D} (hl : ∀ d ∈ l, ¬ P.rem M d) {d : P.Kept M}
    (hd : d ∈ Plan.liftKept M P l) : d.1 ∈ l := by
  have := Plan.map_val_liftKept_of (M := M) (P := P) hl
  rw [← this]; exact List.mem_map_of_mem hd

namespace PendHyp

variable (hh : PendHyp M l a b U L)

include hh

theorem kept1 : ∀ d ∈ (pendPlan M l a b U L).UL', ¬ (pendPlan M l a b U L).rem M d := fun d hd =>
  hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp [pendPlan] at hd ⊢; tauto)

theorem kept3 : ∀ d ∈ (pendPlan M l a b U L).LR', ¬ (pendPlan M l a b U L).rem M d := by
  intro d hd hr
  apply hh.newOuter_kept (M.B.toCombinatorialMap.edgeInv d)
  · rw [hh.newOuter_eq]
    simp only [pendPlan, List.mem_append, List.mem_singleton] at hd
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse]
    rcases hd with hd | hd
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
    · exact Or.inr (Or.inl (by rw [hd]))
  · exact (Plan.rem_edgeInv M _ d).mpr hr

theorem kept2 : ∀ d ∈ (pendPlan M l a b U L).UR', ¬ (pendPlan M l a b U L).rem M d := by
  intro d hd; simp [pendPlan] at hd

theorem kept4 : ∀ d ∈ (pendPlan M l a b U L).LL', ¬ (pendPlan M l a b U L).rem M d := by
  intro d hd; simp [pendPlan] at hd

theorem mkMap_isStd (hOK : (pendPlan M l a b U L).OK M) : (Plan.mkMap hOK).IsStd :=
  Plan.mkMap_isStd hOK (by simp [pendPlan]) hh.kept1

theorem mkMap_LL (hOK : (pendPlan M l a b U L).OK M) : (Plan.mkMap hOK).LL = [] := by
  simp [Plan.mkMap, pendPlan, Plan.liftKept]

/-- **`IsQ` of the peeled map in the pendant case.** -/
theorem mkMap_isQ (hOK : (pendPlan M l a b U L).OK M) : (Plan.mkMap hOK).IsQ := by
  have hUR := hh.mkMap_UR hOK
  have hLL := hh.mkMap_LL hOK
  have hULv := Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L) hh.kept1
  have hLRv := Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L) hh.kept3
  refine ⟨fun d hd => hd, hh.planar_kept hOK, Plan.keptB_isAcyclic hOK hh.junc hh.isQ.acyclic,
    hh.source_kept hOK, hh.sink_kept hOK, ?_, ?_, ?_, ?_, (hh.mkMap_isStd hOK).2, ?_, ?_, ?_, ?_⟩
  · intro d hd
    show M.B.tail d.1
    apply hh.isQ.fwd
    simp only [List.mem_append] at hd ⊢
    rcases hd with ((hd | hd) | hd) | hd
    · have := mem_val_of_mem_liftKept hh.kept1 hd
      simp only [pendPlan, List.mem_append, List.mem_singleton] at this
      rw [hh.UL]; simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil]
      tauto
    · rw [show (Plan.mkMap hOK).UR = [] from hUR] at hd; simp at hd
    · have := mem_val_of_mem_liftKept hh.kept3 hd
      simp only [pendPlan, List.mem_append, List.mem_singleton] at this
      rw [hh.LR]; simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil]
      tauto
    · rw [show (Plan.mkMap hOK).LL = [] from hLL] at hd; simp at hd
  · intro h0
    have : (Plan.mkMap hOK).UL = Plan.liftKept M (pendPlan M l a b U L) (pendPlan M l a b U L).UL' := rfl
    rw [this] at h0; rw [h0] at hULv; simp [pendPlan] at hULv
  · intro h0
    have : (Plan.mkMap hOK).LR = Plan.liftKept M (pendPlan M l a b U L) (pendPlan M l a b U L).LR' := rfl
    rw [this] at h0; rw [h0] at hLRv; simp [pendPlan] at hLRv
  · exact Plan.isCycleList_mkMap hOK hh.kept1 hh.kept2 hh.kept3 hh.kept4 hh.newOuter_nodup hh.newOuter_ne
  · rw [hUR, hLL]; simp
  · intro d
    show M.miss d.1 ↔ _
    rw [hh.isQ.miss_iff, hh.UR, hh.LL, hUR, hLL]; simp
  · intro d hd; rw [hUR] at hd; simp at hd
  · intro d hd; rw [hLL] at hd; simp at hd

end PendHyp

end QMap

end BipolarBusemann

end
