module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR13

/-!
# The face case: structure of the plan (packet K5c, part 14)

Cycles `O` (external, `U ++ X ++ B`), `C` (the face of `α l`, `F ++ Y`), `N` (new external, `U ++ F ++ B`),
nodup and disjointness facts, `FaceHyp.junc` and the data `xl`, `yh` of the junction.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem cover : ∃ L : List D, L.Nodup ∧
    (∀ d, M.B.toCombinatorialMap.faceSucc d ∈ L ↔ d ∈ L) ∧
    L.Perm ((facePlan M l U fwd bwd.length).newOuter M ++
      ((facePlan M l U fwd bwd.length).remE ++
        (facePlan M l U fwd bwd.length).remE.map M.B.toCombinatorialMap.edgeInv)) ∧
    (facePlan M l U fwd bwd.length).newOuter M ≠ [] := by
  have := face_cover hh.isQ hh.LL hh.hl hh.hc
  rwa [hh.plan_eq] at this

theorem nodup_all : ((facePlan M l U fwd bwd.length).newOuter M ++
      ((facePlan M l U fwd bwd.length).remE ++
        (facePlan M l U fwd bwd.length).remE.map M.B.toCombinatorialMap.edgeInv)).Nodup := by
  obtain ⟨L, hnd, -, hperm, -⟩ := hh.cover
  exact hperm.nodup_iff.mp hnd

theorem newOuter_nodup : ((facePlan M l U fwd bwd.length).newOuter M).Nodup :=
  (List.nodup_append.mp hh.nodup_all).1

theorem remE_nodup : ((facePlan M l U fwd bwd.length).remE ++
    (facePlan M l U fwd bwd.length).remE.map M.B.toCombinatorialMap.edgeInv).Nodup :=
  (List.nodup_append.mp hh.nodup_all).2.1

theorem newOuter_ne : (facePlan M l U fwd bwd.length).newOuter M ≠ [] := by
  obtain ⟨L, -, -, -, hne⟩ := hh.cover
  exact hne

theorem newOuter_kept : ∀ d ∈ (facePlan M l U fwd bwd.length).newOuter M,
    ¬ (facePlan M l U fwd bwd.length).rem M d := by
  obtain ⟨L, hnd, -, hperm, -⟩ := hh.cover
  exact Plan.disj_of_cover L hnd hperm

/-- The external cycle, split at the deleted run. -/
theorem O_cycle : IsCycleList M.B.toCombinatorialMap.faceSucc
    (U ++ (l :: M.UR.take bwd.length) ++
      (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv)) := by
  rw [← hh.outer_eq]; exact hh.isQ.outer_cycle

theorem C_cycle : IsCycleList M.B.toCombinatorialMap.faceSucc
    (fwd ++ (bwd ++ [M.B.toCombinatorialMap.edgeInv l])) := by
  rw [← List.append_assoc]; exact hh.cyc

theorem N_cycle : IsCycleList ((facePlan M l U fwd bwd.length).newOuter M).formPerm
    (U ++ fwd ++ (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv)) := by
  rw [← hh.newOuter_eq]
  exact isCycleList_formPerm hh.newOuter_nodup hh.newOuter_ne

theorem B_ne : M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv ≠ [] := by
  intro h0
  have := (List.append_eq_nil_iff.mp h0).2
  have h1 : M.LR = [] := by simpa using this
  exact hh.isQ.lr_ne h1

/-- The last dart of the deleted run and the first dart of the backward run of the face. -/
theorem junc_data : ∃ xl yh : D, (l :: M.UR.take bwd.length).getLast? = some xl ∧
    (bwd ++ [M.B.toCombinatorialMap.edgeInv l]).head? = some yh ∧
    M.B.toCombinatorialMap.edgeInv xl = yh := by
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  rcases hb : bwd with _ | ⟨b0, bs⟩
  · refine ⟨l, M.B.toCombinatorialMap.edgeInv l, ?_, by simp, rfl⟩
    have := hh.len
    simp [hb]
  · have hrev := hh.rev
    rw [hb] at hrev
    have hT : (M.UR.take (b0 :: bs).length) ≠ [] := by
      intro h0
      have := hh.T_length
      rw [hb] at this
      rw [h0] at this
      simp at this
    obtain ⟨T', t, hTt⟩ := List.eq_nil_or_concat (M.UR.take (b0 :: bs).length) |>.resolve_left hT
    refine ⟨t, b0, ?_, by simp, ?_⟩
    · rw [hTt, List.concat_eq_append, ← List.cons_append, List.getLast?_append]; simp
    · rw [hTt, List.concat_eq_append] at hrev
      simp only [List.map_append, List.map_cons, List.map_nil] at hrev
      have h2 : (b0 :: bs).reverse = (T'.map M.B.toCombinatorialMap.edgeInv ++
          [M.B.toCombinatorialMap.edgeInv t]) := by simpa using hrev
      have h3 := congrArg List.getLast? h2
      simp at h3
      exact h3.symm

theorem fwd_ends : ∃ fh fl : D, fwd.head? = some fh ∧ fwd.getLast? = some fl :=
  ⟨fwd.head hh.fwd_ne, fwd.getLast hh.fwd_ne, List.head?_eq_head hh.fwd_ne,
    List.getLast?_eq_getLast_of_ne_nil hh.fwd_ne⟩

theorem junc_cases : ∃ fh fl xl : D, fwd.head? = some fh ∧ fwd.getLast? = some fl ∧
    (l :: M.UR.take bwd.length).getLast? = some xl ∧
    ∀ e ∈ (facePlan M l U fwd bwd.length).newOuter M,
      (facePlan M l U fwd bwd.length).psi M e = M.B.toCombinatorialMap.faceSucc e ∨
      ((facePlan M l U fwd bwd.length).psi M e = fh ∧
        (facePlan M l U fwd bwd.length).psi M e =
          M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l) ∧
        M.B.toCombinatorialMap.faceSucc e =
          M.B.toCombinatorialMap.edgeInv (M.B.toCombinatorialMap.edgeInv l)) ∨
      (e = fl ∧ (facePlan M l U fwd bwd.length).psi M e = M.B.toCombinatorialMap.faceSucc xl ∧
        M.B.toCombinatorialMap.faceSucc e = M.B.toCombinatorialMap.edgeInv xl) := by
  obtain ⟨fh, fl, hfh, hfl⟩ := hh.fwd_ends
  obtain ⟨xl, yh, hxl, hyh, hα2⟩ := hh.junc_data
  refine ⟨fh, fl, xl, hfh, hfl, hxl, ?_⟩
  intro e he
  have hpsi : (facePlan M l U fwd bwd.length).psi M e =
      ((facePlan M l U fwd bwd.length).newOuter M).formPerm e := by
    unfold Plan.psi; rw [if_pos he]
  rw [hh.newOuter_eq] at he hpsi
  have := junc_of_splice3 (α := M.B.toCombinatorialMap.edgeInv) hh.O_cycle hh.C_cycle
    (hh.newOuter_eq ▸ hh.N_cycle) hh.fwd_ne hh.B_ne (xh := l) (yl := M.B.toCombinatorialMap.edgeInv l)
    hxl (by simp) (by simp) hyh hfh hfl (M.B.toCombinatorialMap.edgeInv_invol l) hα2 e he
  rw [hpsi]
  exact this

theorem l_rem : (facePlan M l U fwd bwd.length).rem M l := Or.inl (by simp [facePlan])

theorem edgeInv_l_rem : (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.edgeInv l) :=
  Or.inr (by simp [facePlan, M.B.toCombinatorialMap.edgeInv_invol])

theorem junc : Plan.Junc M (facePlan M l U fwd bwd.length) := by
  intro e _
  by_cases he : e ∈ (facePlan M l U fwd bwd.length).newOuter M
  · obtain ⟨fh, fl, xl, -, -, hxl, H⟩ := hh.junc_cases
    rcases H e he with h1 | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨_, hh.edgeInv_l_rem, h2, h3⟩
    · refine Or.inr ⟨xl, ?_, h2, h3⟩
      exact Or.inl (List.mem_of_getLast? hxl)
  · left; unfold Plan.psi; rw [if_neg he]

end FaceHyp

end QMap

end BipolarBusemann

end
