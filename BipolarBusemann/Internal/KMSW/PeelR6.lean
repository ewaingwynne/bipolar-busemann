module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR5

/-!
# The pendant case of `peel_isQ1`: planarity (packet K5c, part 6)

Under `PendHyp`, the peeled map `Plan.mkMap` of `pendPlan` is connected, acyclic and has Euler characteristic
`2` (generic transfer lemmas of `PeelR1`-`PeelR3`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {l a b : D} {U L : List D}

namespace PendHyp

variable (hh : PendHyp M l a b U L)

include hh

theorem phi_a : M.B.toCombinatorialMap.faceSucc a = l := hh.isQ.phi_UL_last hh.UL

theorem rot_l : M.B.toCombinatorialMap.rot l = M.B.toCombinatorialMap.edgeInv a :=
  hh.isQ.rot_UL_last hh.UL

theorem rot_edgeInv_l : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv l) =
    M.B.toCombinatorialMap.edgeInv l := by
  have := hh.phi
  rw [FaceShape.phi_apply] at this
  have := congrArg M.B.toCombinatorialMap.rot this
  simpa using this.symm

theorem a_kept : ¬ (pendPlan M l a b U L).rem M a :=
  hh.newOuter_kept a (by rw [hh.newOuter_eq]; simp)

theorem l_ne_edgeInv : l ≠ M.B.toCombinatorialMap.edgeInv l :=
  fun h => M.B.toCombinatorialMap.edgeInv_ne l h.symm

theorem remE_nodup : ((pendPlan M l a b U L).remE ++
    (pendPlan M l a b U L).remE.map M.B.toCombinatorialMap.edgeInv).Nodup := by
  simp only [pendPlan, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
  exact hh.l_ne_edgeInv

theorem eulerChar_ge (hOK : (pendPlan M l a b U L).OK M) :
    2 ≤ (Plan.keptCM hOK).eulerChar := by
  have hO := hh.isQ.outer_cycle
  refine Plan.two_le_eulerChar_kept hOK hh.junc [M.B.toCombinatorialMap.edgeInv l] ?_
    (fun d => d ∈ M.outerList) (fun d => ⟨fun hd => hO.mem_of_succ_mem hd, fun hd => hO.succ_mem hd⟩)
    ?_ ?_ hh.newOuter_nodup hh.newOuter_kept hh.newOuter_ne [a] ?_ hh.remE_nodup ?_
    hh.isQ.planar.2
  · intro d hd
    rw [hh.rem_iff] at hd
    rcases hd with rfl | rfl
    · left
      rw [hh.rot_l]
      intro hr
      exact hh.a_kept ((Plan.rem_edgeInv M _ a).mp hr)
    · right; left; simp
  · intro d hd
    rw [hh.rem_iff] at hd
    rw [hh.outer_eq]
    rcases hd with rfl | rfl <;> simp
  · intro d hd
    exact hh.newOuter_sublist.subset hd
  · intro d hd
    refine ⟨a, by simp, hO.sameCycle (by rw [hh.outer_eq]; simp) hd⟩
  · simp [pendPlan]

theorem isConnected_kept (hOK : (pendPlan M l a b U L).OK M) : (Plan.keptCM hOK).IsConnected := by
  have hk : ¬ (pendPlan M l a b U L).rem M (M.B.toCombinatorialMap.edgeInv a) :=
    fun hr => hh.a_kept ((Plan.rem_edgeInv M _ a).mp hr)
  refine Plan.isConnected_keptCM hOK hh.junc hh.isQ.planar.1 ⟨_, hk⟩ ?_
  intro e he
  rw [hh.rem_iff] at he
  rcases he with he | he
  · have : e.1 = a := by
      apply M.B.toCombinatorialMap.faceSucc.injective
      rw [he, hh.phi_a]
    have e1 : Plan.keptAlpha M (pendPlan M l a b U L) e = ⟨_, hk⟩ := Subtype.ext (by simp [this])
    rw [e1]; exact Plan.KConn.refl _ _
  · have : e.1 = l := by
      apply M.B.toCombinatorialMap.faceSucc.injective
      rw [he, hh.phi]
    exact absurd (by rw [hh.rem_iff]; exact Or.inl this) e.2

theorem planar_kept (hOK : (pendPlan M l a b U L).OK M) : (Plan.keptCM hOK).IsPlanar := by
  have hne : Nonempty (Plan.Kept M (pendPlan M l a b U L)) := ⟨⟨a, hh.a_kept⟩⟩
  have hle := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected (Plan.keptCM hOK)
    (hh.isConnected_kept hOK)
  exact ⟨hh.isConnected_kept hOK, le_antisymm hle (hh.eulerChar_ge hOK)⟩

end PendHyp

end QMap

end BipolarBusemann

end
