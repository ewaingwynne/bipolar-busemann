module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR21

/-!
# The face case: `glue (peel M) ≅ M` (packet K5c, part 22)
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

theorem remE_len : (facePlan M l U fwd bwd.length).remE.length = bwd.length + 1 := by
  simp [facePlan, hh.T_length]

theorem tail_remE : ∀ d ∈ (facePlan M l U fwd bwd.length).remE, M.B.tail d := by
  intro d hd
  simp only [facePlan, List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact hh.isQ.fwd d (by rw [hh.UL]; simp)
  · exact hh.isQ.fwd d (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inr (List.mem_of_mem_take hd)))))))

theorem adm_mkMap (hOK : (facePlan M l U fwd bwd.length).OK M) :
    (Plan.mkMap hOK).UL.length = U.length + fwd.length := by
  have := congrArg List.length (hh.UL_val hOK)
  simpa using this

/-- **`glue ∘ peel = id`, face case.** -/
theorem glue_peel (hOK : (facePlan M l U fwd bwd.length).OK M) :
    ∃ hS : (Plan.mkMap hOK).IsStd,
      Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 (.face (fwd.length - 1) bwd.length)) M) := by
  have hS := hh.mkMap_isStd hOK
  refine ⟨hS, ?_⟩
  set M' := Plan.mkMap hOK with hM'
  have hQ' : M'.IsQ := hh.mkMap_isQ hOK
  have hLL : M'.LL = [] := hh.mkMap_LL hOK
  have hULv : M'.UL.map Subtype.val = U ++ fwd := hh.UL_val hOK
  have hURv : M'.UR.map Subtype.val = M.UR.drop bwd.length := hh.UR_val hOK
  have hLRv : M'.LR.map Subtype.val = M.LR := hh.LR_val hOK
  have hlenUL : M'.UL.length = U.length + fwd.length := hh.adm_mkMap hOK
  have hfwdlen : 0 < fwd.length := List.length_pos_iff.mpr hh.fwd_ne
  set x := fwd.length - 1 with hxdef
  have hx : x + 1 ≤ M'.UL.length := by omega
  have hnN : glueN M' (.face x bwd.length) = bwd.length + 1 := rfl
  have hn : glueN M' (.face x bwd.length) = (facePlan M l U fwd bwd.length).remE.length := by
    rw [hnN, hh.remE_len]
  have hRn := hh.remE_nodup
  let e := Plan.keptEquiv (M := M) (glueN M' (.face x bwd.length)) hn hRn
  have hnm := hh.isQ.noMissing
  have hcyc := glue_face_cycChains hQ'.glueHyp (y := bwd.length) hx
  have hk : M'.UL.length - (x + 1) = U.length := by omega
  have hfaceStep : (facePlan M l U fwd bwd.length).step = .face x bwd.length := rfl
  have f1 : (e ∘ Sum.inl : Plan.Kept M (facePlan M l U fwd bwd.length) → D) = Subtype.val := rfl
  have f2 : (e ∘ Sum.inl ∘ M'.B.edgeInv : Plan.Kept M (facePlan M l U fwd bwd.length) → D) =
      M.B.toCombinatorialMap.edgeInv ∘ Subtype.val := rfl
  have f3 : (e ∘ Sum.inr : Fin (2 * glueN M' (.face x bwd.length)) → D) = Plan.rv M _ _ hn := rfl
  have e4 : List.map (M.B.toCombinatorialMap.edgeInv ∘ Subtype.val) M'.LR.reverse =
      M.LR.reverse.map M.B.toCombinatorialMap.edgeInv := by
    rw [← List.map_map, List.map_reverse, hLRv]
  have htake : (M'.UL.take (M'.UL.length - (x + 1))).map Subtype.val = U := by
    rw [List.map_take, hULv, hk]
    exact List.take_left' rfl
  have hdrop : (M'.UL.drop (M'.UL.length - (x + 1))).map Subtype.val = fwd := by
    rw [List.map_drop, hULv, hk]
    exact List.drop_left' rfl
  have hY : (facePlan M l U fwd bwd.length).remE.map M.B.toCombinatorialMap.edgeInv =
      (bwd ++ [M.B.toCombinatorialMap.edgeInv l]).reverse := by
    have := hh.rev
    simp only [facePlan, List.map_cons, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append]
    rw [← this]
  have hmap1 : ((M'.UL.take (M'.UL.length - (x + 1))).map Sum.inl ++
        (newF (glueN M' (.face x bwd.length))).map Sum.inr ++
        (M'.UR ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl).map e = M.outerList := by
    rw [hh.outer_eq]
    simp only [List.map_append, List.map_map]
    rw [f1, f2, f3, newF_rv _ hn, hLL, htake, e4, hURv]
    simp [facePlan]
  have hmap2 : ((M'.UL.drop (M'.UL.length - (x + 1))).map Sum.inl ++
        (newB (glueN M' (.face x bwd.length))).map Sum.inr).map e =
      fwd ++ (bwd ++ [M.B.toCombinatorialMap.edgeInv l]) := by
    simp only [List.map_append, List.map_map]
    rw [f1, f3, newB_rv _ hn, hdrop, hY, List.reverse_reverse]
  have hcyc1' : CycChain M.B.toCombinatorialMap.faceSucc
      (((M'.UL.take (M'.UL.length - (x + 1))).map Sum.inl ++
        (newF (glueN M' (.face x bwd.length))).map Sum.inr ++
        (M'.UR ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl).map e) := by
    rw [hmap1]; exact (isCycleList_iff.mp hh.isQ.outer_cycle).2.2
  have hcyc2' : CycChain M.B.toCombinatorialMap.faceSucc
      (((M'.UL.drop (M'.UL.length - (x + 1))).map Sum.inl ++
        (newB (glueN M' (.face x bwd.length))).map Sum.inr).map e) := by
    rw [hmap2]; exact (isCycleList_iff.mp hh.C_cycle).2.2
  have hOL : M'.outerList.map Subtype.val = (facePlan M l U fwd bwd.length).newOuter M :=
    Plan.mkMap_outerList_val hOK hh.kept1 hh.kept2 hh.kept3 hh.kept4
  have hnnz : 0 < glueN M' (.face x bwd.length) := by omega
  refine ⟨{ e := e
            edgeInv_comm := ?_
            phi_comm := ?_
            tail_iff := ?_
            miss_iff := ?_
            UL_eq := ?_
            UR_eq := ?_
            LR_eq := ?_
            LL_eq := ?_ }⟩
  · rintro (d | j)
    · rfl
    · show e (Sum.inr (KState.alphaPerm _ j)) = _
      simp only [e, Plan.keptEquiv_inr, Plan.rv_xor]
  · intro z
    show e ((glueCM M' (.face x bwd.length)).faceSucc z) = _
    rw [glueCM_faceSucc]
    by_cases hz1 : z ∈ ((M'.UL.take (M'.UL.length - (x + 1))).map Sum.inl ++
        (newF (glueN M' (.face x bwd.length))).map Sum.inr ++
        (M'.UR ++ M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl)
    · exact chain_comm e hcyc.1 hcyc1' hz1
    by_cases hz2 : z ∈ ((M'.UL.drop (M'.UL.length - (x + 1))).map Sum.inl ++
        (newB (glueN M' (.face x bwd.length))).map Sum.inr)
    · exact chain_comm e hcyc.2 hcyc2' hz2
    rcases z with d | j
    · have hd : d ∉ M'.outerList := by
        intro hd; apply hz1
        simp only [outerList, List.mem_append] at hd
        rcases hd with ((hd | hd) | hd) | hd
        · by_cases hdt : d ∈ M'.UL.take (M'.UL.length - (x + 1))
          · simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
            exact Or.inl (Or.inl hdt)
          · exfalso; apply hz2
            have : d ∈ M'.UL.drop (M'.UL.length - (x + 1)) := by
              have h1 := List.take_append_drop (M'.UL.length - (x + 1)) M'.UL
              have h2 : d ∈ M'.UL := hd
              rw [← h1] at h2
              exact (List.mem_append.mp h2).resolve_left hdt
            simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
            exact Or.inl this
        · simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
          exact Or.inr (Or.inl (Or.inl hd))
        · simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
          exact Or.inr (Or.inl (Or.inr (List.mem_map.mp hd)))
        · rw [hLL] at hd; simp at hd
      have hd' : M'.B.toCombinatorialMap.faceSucc d ∉ M'.outerList :=
        fun hh' => hd (hQ'.outer_cycle.mem_of_succ_mem hh')
      have e1 : gluePhi M' (.face x bwd.length) (Sum.inl d) =
          Sum.inl (M'.B.toCombinatorialMap.faceSucc d) := by
        show glueRho M' (.face x bwd.length) (Sum.inl (M'.B.toCombinatorialMap.faceSucc d)) = _
        exact glueRho_fix_inl hQ'.glueHyp (t := .face x bwd.length) hx hd'
      rw [e1]
      have hdN : d.1 ∉ (facePlan M l U fwd bwd.length).newOuter M := by
        intro hm
        rw [← hOL] at hm
        obtain ⟨y, hy, hyd⟩ := List.mem_map.mp hm
        exact hd (Subtype.ext hyd ▸ hy)
      show (M'.B.toCombinatorialMap.faceSucc d).1 = _
      rw [show M'.B.toCombinatorialMap.faceSucc = Plan.keptPsi hOK from Plan.keptCM_faceSucc hOK,
        Plan.keptPsi_val]
      unfold Plan.psi; rw [if_neg hdN]; rfl
    · exfalso
      have hj : j.1 < 2 * glueN M' (.face x bwd.length) := j.2
      rcases Nat.mod_two_eq_zero_or_one j.1 with h1 | h1
      · apply hz1
        have : j ∈ newF (glueN M' (.face x bwd.length)) := (mem_newF j).mpr h1
        simp only [List.mem_append, List.mem_map, Sum.inr.injEq, exists_eq_right]
        exact Or.inl (Or.inr this)
      · apply hz2
        have : j ∈ newB (glueN M' (.face x bwd.length)) := (mem_newB j).mpr h1
        simp only [List.mem_append, List.mem_map, Sum.inr.injEq, exists_eq_right]
        exact Or.inr this
  · rintro (d | j)
    · exact Iff.rfl
    · show M.B.tail (Plan.rv M _ _ hn j) ↔ _
      exact tail_rv_iff hnm _ hn hh.tail_remE j
  · rintro (d | j)
    · exact Iff.rfl
    · show M.miss (Plan.rv M _ _ hn j) ↔ 2 ≤ j.1
      have hjlt : j.1 < 2 * (bwd.length + 1) := by
        have h1 : j.1 < 2 * glueN (Plan.mkMap hOK) (.face x bwd.length) := j.2
        have h2 : glueN (Plan.mkMap hOK) (.face x bwd.length) = bwd.length + 1 := hnN
        omega
      have hmem : ∀ (k : ℕ) (hk : k < (facePlan M l U fwd bwd.length).remE.length), k ≠ 0 →
          (facePlan M l U fwd bwd.length).remE[k]'hk ∈ M.UR := by
        intro k hk hk0
        simp only [facePlan, List.getElem_cons, hk0, dif_neg, not_false_eq_true]
        exact List.mem_of_mem_take (List.getElem_mem _)
      have hmiss := miss_active hh.isQ (l := l) (by rw [hh.UL]; simp)
      by_cases hi0 : j.1 / 2 = 0
      · have hj2 : ¬ 2 ≤ j.1 := by omega
        simp only [hj2, iff_false]
        rcases Nat.mod_two_eq_zero_or_one j.1 with h1 | h1
        · rw [Plan.rv_even _ hn j h1]
          simp only [hi0, facePlan, List.getElem_cons_zero]
          exact hmiss.1
        · rw [Plan.rv_odd _ hn j h1]
          simp only [hi0, facePlan, List.getElem_cons_zero]
          exact hmiss.2
      · have hj2 : 2 ≤ j.1 := by omega
        simp only [hj2, iff_true]
        have hk : j.1 / 2 < (facePlan M l U fwd bwd.length).remE.length := by
          rw [hh.remE_len]; omega
        rcases Nat.mod_two_eq_zero_or_one j.1 with h1 | h1
        · rw [Plan.rv_even _ hn j h1]
          exact (hh.isQ.miss_iff _).mpr (Or.inl (hmem _ hk hi0))
        · rw [Plan.rv_odd _ hn j h1]
          refine (hh.isQ.miss_iff _).mpr (Or.inr (Or.inr (Or.inl ?_)))
          rw [M.B.toCombinatorialMap.edgeInv_invol]
          exact hmem _ hk hi0
  · show M.UL = (glueUL M' (.face x bwd.length)).map e
    simp only [glueUL, List.map_append, List.map_map]
    rw [f1, htake, List.map_take, f3, newF_rv _ hn, hh.UL]
    simp [facePlan]
  · show M.UR = (glueUR M' (.face x bwd.length)).map e
    simp only [glueUR, List.map_append, List.map_map]
    rw [f1, hURv, List.map_drop, f3, newF_rv _ hn]
    simp only [facePlan, List.drop_succ_cons, List.drop_zero]
    exact hh.UR_split
  · show M.LR = (glueLR M' (.face x bwd.length)).map e
    simp only [glueLR, List.map_map]
    rw [f1, hLRv]
  · show M.LL = (glueLL M' (.face x bwd.length)).map e
    simp [glueLL, hLL, hh.LL]

end FaceHyp

end QMap

end BipolarBusemann

end
