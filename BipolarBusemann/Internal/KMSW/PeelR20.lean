module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR19

/-!
# The face case: `IsQ` of the peeled map (packet K5c, part 20)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem mem_liftKept_iff {P : Plan D} (l : List D) (d : P.Kept M) :
    d ∈ Plan.liftKept M P l ↔ d.1 ∈ l := by
  classical
  have h := Plan.map_val_liftKept (M := M) (P := P) l
  constructor
  · intro hd
    have : d.1 ∈ (Plan.liftKept M P l).map Subtype.val := List.mem_map_of_mem hd
    rw [h] at this
    exact (List.mem_filter.mp this).1
  · intro hd
    have : d.1 ∈ (Plan.liftKept M P l).map Subtype.val := by
      rw [h]; exact List.mem_filter.mpr ⟨hd, by simpa using d.2⟩
    obtain ⟨y, hy, hyd⟩ := List.mem_map.mp this
    rwa [Subtype.ext hyd] at hy

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem kept1 : ∀ d ∈ (facePlan M l U fwd bwd.length).UL', ¬ (facePlan M l U fwd bwd.length).rem M d := by
  intro d hd
  simp only [facePlan, List.mem_append] at hd
  rcases hd with hd | hd
  · exact hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp [hd])
  · exact hh.fwd_kept d hd

theorem kept2 : ∀ d ∈ (facePlan M l U fwd bwd.length).UR', ¬ (facePlan M l U fwd bwd.length).rem M d := by
  intro d hd
  exact hh.newOuter_kept d (by rw [hh.newOuter_eq]; simp only [facePlan] at hd; simp [hd])

theorem kept3 : ∀ d ∈ (facePlan M l U fwd bwd.length).LR', ¬ (facePlan M l U fwd bwd.length).rem M d := by
  intro d hd hr
  apply hh.newOuter_kept (M.B.toCombinatorialMap.edgeInv d)
  · rw [hh.newOuter_eq]
    simp only [facePlan] at hd
    simp only [List.mem_append, List.mem_map, List.mem_reverse]
    exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
  · exact (Plan.rem_edgeInv M _ d).mpr hr

theorem kept4 : ∀ d ∈ (facePlan M l U fwd bwd.length).LL', ¬ (facePlan M l U fwd bwd.length).rem M d := by
  intro d hd; simp [facePlan] at hd

theorem mkMap_isStd (hOK : (facePlan M l U fwd bwd.length).OK M) : (Plan.mkMap hOK).IsStd :=
  Plan.mkMap_isStd hOK (by simp [facePlan, hh.fwd_ne]) hh.kept1

theorem mkMap_LL (hOK : (facePlan M l U fwd bwd.length).OK M) : (Plan.mkMap hOK).LL = [] := by
  simp [Plan.mkMap, facePlan, Plan.liftKept]

theorem mem_UR_iff (hOK : (facePlan M l U fwd bwd.length).OK M) (d : Plan.Kept M (facePlan M l U fwd bwd.length)) :
    d ∈ (Plan.mkMap hOK).UR ↔ d.1 ∈ M.UR := by
  show d ∈ Plan.liftKept M (facePlan M l U fwd bwd.length) (M.UR.drop bwd.length) ↔ _
  rw [mem_liftKept_iff]
  constructor
  · exact List.mem_of_mem_drop
  · intro hd
    have h1 := hh.UR_split
    rw [h1] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact absurd (Or.inl (List.mem_cons_of_mem _ hd)) d.2
    · exact hd

/-- **`IsQ` of the peeled map in the face case.** -/
theorem mkMap_isQ (hOK : (facePlan M l U fwd bwd.length).OK M) : (Plan.mkMap hOK).IsQ := by
  have hLL := hh.mkMap_LL hOK
  have hm := hh.isQ.noMissing
  have hdisj := hh.isQ.disj
  have hULv := hh.UL_val hOK
  have hURv := hh.UR_val hOK
  have hLRv := hh.LR_val hOK
  have hUL1 : ∀ d ∈ (Plan.mkMap hOK).UL, d.1 ∈ U ++ fwd := fun d hd => by
    rw [← hULv]; exact List.mem_map_of_mem hd
  have hUR1 : ∀ d ∈ (Plan.mkMap hOK).UR, d.1 ∈ M.UR := fun d hd => by
    have : d.1 ∈ M.UR.drop bwd.length := by rw [← hURv]; exact List.mem_map_of_mem hd
    exact List.mem_of_mem_drop this
  have hLR1 : ∀ d ∈ (Plan.mkMap hOK).LR, d.1 ∈ M.LR := fun d hd => by
    rw [← hLRv]; exact List.mem_map_of_mem hd
  have hfwd : ∀ x, (x ∈ M.UL ∨ x ∈ M.UR ∨ x ∈ M.LR) → M.B.tail x := fun x hx =>
    hh.isQ.fwd x (by simp only [List.mem_append]; tauto)
  have hULU : ∀ x ∈ U, x ∈ M.UL := fun x hx => by rw [hh.UL]; simp [hx]
  refine ⟨fun d hd => hd, hh.planar_kept hOK, Plan.keptB_isAcyclic hOK hh.junc hh.isQ.acyclic,
    hh.source_kept hOK, hh.sink_kept hOK, ?_, hh.mkMap_UL_ne hOK, ?_, ?_, (hh.mkMap_isStd hOK).2,
    ?_, ?_, ?_, ?_⟩
  · intro d hd
    show M.B.tail d.1
    simp only [List.mem_append] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · have h2 := hUL1 d hd
      simp only [List.mem_append] at h2
      rcases h2 with h2 | h2
      · exact hfwd _ (Or.inl (hULU _ h2))
      · exact hh.fwd_tail d.1 h2
    · exact hfwd _ (Or.inr (Or.inl (hUR1 d hd)))
    · exact hfwd _ (Or.inr (Or.inr (hLR1 d hd)))
    · rw [hLL] at hd; simp at hd
  · intro h0
    rw [h0] at hLRv; simp at hLRv
    exact hh.isQ.lr_ne hLRv
  · exact Plan.isCycleList_mkMap hOK hh.kept1 hh.kept2 hh.kept3 hh.kept4 hh.newOuter_nodup hh.newOuter_ne
  · rw [hLL, List.append_nil]
    refine ⟨?_, ?_⟩
    · refine List.Nodup.of_map Subtype.val ?_
      rw [hURv]
      exact hh.isQ.UR_nodup.sublist (List.drop_sublist _ _)
    · intro d hd
      have hdUR := hUR1 d hd
      refine ⟨fun h1 => ?_, fun h1 => (hdisj.2 d.1 (List.mem_append.mpr (Or.inl hdUR))).2 (hLR1 d h1)⟩
      have h2 := hUL1 d h1
      simp only [List.mem_append] at h2
      rcases h2 with h2 | h2
      · exact (hdisj.2 d.1 (List.mem_append.mpr (Or.inl hdUR))).1 (hULU _ h2)
      · exact hh.notC_of_O (hh.isQ.mem_outer_of_UR hdUR) (by simp [h2])
  · intro d
    show M.miss d.1 ↔ _
    rw [hh.isQ.miss_iff, hh.LL, hLL, hh.mem_UR_iff hOK d]
    have h2 : (Plan.mkMap hOK).B.toCombinatorialMap.edgeInv d ∈ (Plan.mkMap hOK).UR ↔
        M.B.toCombinatorialMap.edgeInv d.1 ∈ M.UR :=
      hh.mem_UR_iff hOK (Plan.keptAlpha M _ d)
    rw [h2]
    simp
  · intro d hd e he hev
    have hs := (Plan.sameCycle_rot_of_keptRot hh.junc ((FaceShape.vtx_eq_iff (Plan.keptB hOK) e d).mp hev))
    exact Subtype.ext (hh.isQ.p3_ur d.1 (hUR1 d hd) e.1 he ((FaceShape.vtx_eq_iff M.B _ _).mpr hs))
  · intro d hd; rw [hLL] at hd; simp at hd

end FaceHyp

end QMap

end BipolarBusemann

end
