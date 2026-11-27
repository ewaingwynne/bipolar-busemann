module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR9
public import BipolarBusemann.Internal.KMSW.PeelQMissRes

/-!
# The pendant case: `glue (peel M) ≅ M` (packet K5c, part 10)

`PendHyp.glue_peel`: gluing the pendant edge back onto the peeled map `mkMap` of `pendPlan` gives a marked map
isomorphic to `M`.  The dart bijection is `Plan.keptEquiv`; `phi_comm` is read on the external cycle of the glued
map (`glue_east_b_cycChain`) and on the darts off it.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

theorem chain_comm {X Y : Type*} {π : Equiv.Perm X} {σ : Equiv.Perm Y} {l : List X} (f : X → Y)
    (hπ : CycChain π l) (hσ : CycChain σ (l.map f)) {x : X} (hx : x ∈ l) : f (π x) = σ (f x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h1 := hπ.getElem i hi
  have h2 := hσ.getElem i (by simpa using hi)
  simp only [List.getElem_map, List.length_map] at h2
  rw [h1]; exact h2.symm

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {l a b : D} {U L : List D}

theorem tail_rv_iff (hnm : ∀ d, ¬ M.B.missing d) {P : Plan D} (n : ℕ) (hn : n = P.remE.length)
    (hfw : ∀ d ∈ P.remE, M.B.tail d) (j : Fin (2 * n)) :
    M.B.tail (Plan.rv M P n hn j) ↔ j.1 % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one j.1 with h1 | h1
  · rw [Plan.rv_even n hn j h1]
    exact ⟨fun _ => h1, fun _ => hfw _ (List.getElem_mem _)⟩
  · rw [Plan.rv_odd n hn j h1]
    refine ⟨fun h' => ?_, fun h' => by omega⟩
    exact absurd (hfw _ (List.getElem_mem _)) ((FaceShape.tail_edgeInv hnm _).mp h')

namespace PendHyp

variable (hh : PendHyp M l a b U L)

include hh

theorem remE_len : (pendPlan M l a b U L).remE.length = 1 := rfl

theorem glueN_eq (hOK : (pendPlan M l a b U L).OK M) :
    glueN (Plan.mkMap hOK) .east = 1 := glueN_east_b (hh.mkMap_UR hOK)

/-- **`glue ∘ peel = id`, pendant case.** -/
theorem glue_peel (hOK : (pendPlan M l a b U L).OK M) :
    ∃ hS : (Plan.mkMap hOK).IsStd, Nonempty (QIso (glue (Plan.mkMap hOK) hS.1 .east) M) := by
  have hS := hh.mkMap_isStd hOK
  refine ⟨hS, ?_⟩
  set M' := Plan.mkMap hOK with hM'
  have hQ' : M'.IsQ := hh.mkMap_isQ hOK
  have hUR : M'.UR = [] := hh.mkMap_UR hOK
  have hLL : M'.LL = [] := hh.mkMap_LL hOK
  have hn1 : glueN M' .east = 1 := hh.glueN_eq hOK
  have hn : glueN M' .east = (pendPlan M l a b U L).remE.length := by rw [hn1]; rfl
  have hRn := hh.remE_nodup
  let e := Plan.keptEquiv (M := M) (glueN M' .east) hn hRn
  have hfw : ∀ d ∈ (pendPlan M l a b U L).remE, M.B.tail d := by
    intro d hd; simp [pendPlan] at hd; rw [hd]; exact hh.tail_l
  have hnm := hh.isQ.noMissing
  have hcyc := glue_east_b_cycChain hQ'.glueHyp hUR
  have hULv : M'.UL.map Subtype.val = U ++ [a] :=
    Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L) hh.kept1
  have hLRv : M'.LR.map Subtype.val = L ++ [b] :=
    Plan.map_val_liftKept_of (M := M) (P := pendPlan M l a b U L) hh.kept3
  have hnF := newF_eq_of_one hn1
  have hnB := newB_eq_of_one hn1
  have f3 : e (Sum.inr ⟨0, by omega⟩) = l := by
    simp only [e, Plan.keptEquiv_inr]
    simp [Plan.rv, pendPlan]
  have f4 : e (Sum.inr ⟨1, by omega⟩) = M.B.toCombinatorialMap.edgeInv l := by
    simp only [e, Plan.keptEquiv_inr]
    simp [Plan.rv, pendPlan]
  have hmap : ((M'.UL.map Sum.inl ++
        ((newF (glueN M' .east)) ++ (newB (glueN M' .east))).map Sum.inr ++
        (M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl).map e) = M.outerList := by
    rw [hh.outer_eq]
    simp only [List.map_append, List.map_map, hnF, hnB, hLL]
    have f1 : (e ∘ Sum.inl : Plan.Kept M (pendPlan M l a b U L) → D) = Subtype.val := rfl
    have f2 : (e ∘ Sum.inl ∘ M'.B.edgeInv : Plan.Kept M (pendPlan M l a b U L) → D) =
        M.B.toCombinatorialMap.edgeInv ∘ Subtype.val := rfl
    rw [f1, f2]
    simp only [List.map_cons, List.map_nil, Function.comp, f3, f4, List.reverse_nil]
    rw [hULv, ← List.map_map, List.map_reverse, hLRv]
    simp
  have hcyc' : CycChain M.B.toCombinatorialMap.faceSucc
      ((M'.UL.map Sum.inl ++ ((newF (glueN M' .east)) ++ (newB (glueN M' .east))).map Sum.inr ++
        (M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl).map e) := by
    rw [hmap]; exact (isCycleList_iff.mp hh.isQ.outer_cycle).2.2
  have hOL : M'.outerList.map Subtype.val = (pendPlan M l a b U L).newOuter M :=
    Plan.mkMap_outerList_val hOK hh.kept1 hh.kept2 hh.kept3 hh.kept4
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
  · intro x
    show e ((glueCM M' .east).faceSucc x) = _
    rw [glueCM_faceSucc]
    by_cases hx : x ∈ (M'.UL.map Sum.inl ++ ((newF (glueN M' .east)) ++ (newB (glueN M' .east))).map Sum.inr ++
        (M'.LR.reverse.map M'.B.toCombinatorialMap.edgeInv ++
          M'.LL.reverse.map M'.B.toCombinatorialMap.edgeInv).map Sum.inl)
    · exact chain_comm e hcyc hcyc' hx
    · rcases x with d | j
      · have hd : d ∉ M'.outerList := by
          intro hd; apply hx
          simp only [outerList, List.mem_append] at hd
          simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
          rcases hd with ((hd | hd) | hd) | hd
          · exact Or.inl (Or.inl hd)
          · rw [hUR] at hd; simp at hd
          · exact Or.inr (Or.inl (List.mem_map.mp hd))
          · exact Or.inr (Or.inr (List.mem_map.mp hd))
        have hd' : M'.B.toCombinatorialMap.faceSucc d ∉ M'.outerList :=
          fun hh' => hd (hQ'.outer_cycle.mem_of_succ_mem hh')
        have e1 : gluePhi M' .east (Sum.inl d) = Sum.inl (M'.B.toCombinatorialMap.faceSucc d) := by
          show glueRho M' .east (Sum.inl (M'.B.toCombinatorialMap.faceSucc d)) = _
          exact glueRho_fix_inl hQ'.glueHyp (t := .east) trivial hd'
        rw [e1]
        have hdN : d.1 ∉ (pendPlan M l a b U L).newOuter M := by
          intro hm
          rw [← hOL] at hm
          obtain ⟨y, hy, hyd⟩ := List.mem_map.mp hm
          exact hd (Subtype.ext hyd ▸ hy)
        show (M'.B.toCombinatorialMap.faceSucc d).1 = _
        rw [show M'.B.toCombinatorialMap.faceSucc = Plan.keptPsi hOK from Plan.keptCM_faceSucc hOK,
          Plan.keptPsi_val]
        unfold Plan.psi; rw [if_neg hdN]; rfl
      · exfalso; apply hx
        have hj : j.1 < 2 * glueN (Plan.mkMap hOK) .east := j.2
        have hn1' : glueN (Plan.mkMap hOK) .east = 1 := hn1
        have h2 : j.1 = 0 ∨ j.1 = 1 := by omega
        simp only [List.mem_append, List.mem_map, hnF, hnB, List.mem_singleton, Sum.inr.injEq,
          Fin.ext_iff]
        exact Or.inl (Or.inr ⟨j, h2, rfl⟩)
  · rintro (d | j)
    · exact Iff.rfl
    · show M.B.tail (Plan.rv M _ _ hn j) ↔ _
      exact tail_rv_iff hnm _ hn hfw j
  · rintro (d | j)
    · show M.miss d.1 ↔ (M'.miss d ∧ ¬ (M'.UR.head? = some d ∨
        M'.UR.head?.map M'.B.toCombinatorialMap.edgeInv = some d))
      rw [hUR]
      simp only [List.head?_nil, Option.map_none, reduceCtorEq, or_self, not_false_eq_true, and_true]
      rfl
    · show M.miss (Plan.rv M _ _ hn j) ↔ False
      have hmiss := miss_active hh.isQ (l := l) (by simp [hh.UL])
      rcases (hh.rem_iff _).mp (Plan.rv_rem (M := M) _ hn j) with h1 | h1
      · rw [h1]; exact iff_false_intro hmiss.1
      · rw [h1]; exact iff_false_intro hmiss.2
  · show M.UL = (glueUL M' .east).map e
    simp only [glueUL, hUR, hnF, List.take_nil, List.map_nil, List.take_succ_cons, List.take_zero,
      List.map_cons, List.nil_append, List.map_append, List.map_map]
    rw [show (e ∘ Sum.inl : Plan.Kept M (pendPlan M l a b U L) → D) = Subtype.val from rfl, hULv, f3, hh.UL]
    simp
  · show M.UR = (glueUR M' .east).map e
    simp [glueUR, hUR, hh.UR]
  · show M.LR = (glueLR M' .east).map e
    simp only [glueLR, hnF, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.map_append, List.map_map]
    rw [show (e ∘ Sum.inl : Plan.Kept M (pendPlan M l a b U L) → D) = Subtype.val from rfl, hLRv, f3, hh.LR]
    simp
  · show M.LL = (glueLL M' .east).map e
    simp [glueLL, hLL, hh.LL]

end PendHyp

end QMap

end BipolarBusemann

end
