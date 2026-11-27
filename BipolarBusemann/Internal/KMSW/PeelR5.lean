module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR4
public import BipolarBusemann.Internal.KMSW.PeelQOK

/-!
# The pendant case of `peel_isQ1`: the plan (packet K5c, part 5)

The explicit plan `pendPlan` of the pendant case, its external lists, junction-regularity (`pend_junc`),
the deleted darts (`pend_rem_iff`) and the data of the Euler count.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

theorem isCycleList_formPerm {l : List D} (hnd : l.Nodup) (hne : l ≠ []) :
    IsCycleList (List.formPerm l) l := by
  refine ⟨hne, hnd, fun i hi => ?_⟩
  exact List.formPerm_apply_getElem l hnd i hi

/-- Junction-regularity from a splice of an external list: `O = A ++ X ++ B` is a cycle of `φ`, the new list
is `A ++ B`; `x` is the last entry of `X` and `α x` its first. -/
theorem junc_of_splice {φ ψ : Equiv.Perm D} {α : D → D} {A X B : List D} (hO : IsCycleList φ (A ++ X ++ B))
    (hN : IsCycleList ψ (A ++ B)) (hA : A ≠ []) (hB : B ≠ []) {xl xh : D} (hxl : X.getLast? = some xl)
    (hxh : X.head? = some xh) (hα : α xl = xh) :
    ∀ e ∈ A ++ B, ψ e = φ e ∨ (ψ e = φ xl ∧ φ e = α xl) := by
  intro e he
  have hX : X ≠ [] := by rintro rfl; simp at hxl
  obtain ⟨a0, ha0⟩ : ∃ a0, A.head? = some a0 := ⟨A.head hA, List.head?_eq_head hA⟩
  obtain ⟨b0, hb0⟩ : ∃ b0, B.head? = some b0 := ⟨B.head hB, List.head?_eq_head hB⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, B.getLast? = some b1 := ⟨B.getLast hB, List.getLast?_eq_getLast_of_ne_nil hB⟩
  rcases hN.lin_or_wrap he with hl | hw
  · rcases lin_append hl with h1 | h1 | ⟨h1, h2⟩
    · left
      rw [hN.apply_of_lin (lin_append_left B h1), hO.apply_of_lin
        (lin_append_left B (lin_append_left X h1))]
    · left
      rw [hN.apply_of_lin (lin_append_right A h1), hO.apply_of_lin (lin_append_right (A ++ X) h1)]
    · right
      refine ⟨?_, ?_⟩
      · rw [hN.apply_of_lin (lin_append_cross h1 h2)]
        exact (hO.apply_of_lin (lin_append_cross (A := A ++ X) (by simp [List.getLast?_append, hxl])
          h2)).symm
      · rw [hα]
        exact hO.apply_of_lin (lin_append_left B (lin_append_cross h1 hxh))
  · left
    have h1 : (A ++ B).getLast? = some e := hw.1
    have h2 : (A ++ B).head? = some (ψ e) := hw.2
    have h1' : B.getLast? = some e := by simpa [List.getLast?_append, hb1] using h1
    have h2' : A.head? = some (ψ e) := by simpa [List.head?_append, ha0] using h2
    rw [hN.apply_of_wrap hw]
    refine (hO.apply_of_wrap ⟨?_, ?_⟩).symm
    · simp [List.getLast?_append, h1']
    · simp [List.head?_append, h2']

/-- The explicit plan of the pendant case. -/
def pendPlan (M : QMap D) (l a b : D) (U L : List D) : Plan D :=
  ⟨.east, [l], M.miss, U ++ [a], [], L ++ [b], []⟩

/-- The hypotheses of the pendant case: `UL = U ++ [a, l]`, `UR = []`, `LR = L ++ [b, l]`, and `φ l = α l`. -/
structure PendHyp (M : QMap D) (l a b : D) (U L : List D) : Prop where
  isQ : M.IsQ
  LL : M.LL = []
  UL : M.UL = U ++ [a, l]
  UR : M.UR = []
  LR : M.LR = L ++ [b, l]
  phi : M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l

namespace PendHyp

variable {l a b : D} {U L : List D} (hh : PendHyp M l a b U L)

include hh

theorem outer_eq : M.outerList = ((U ++ [a]) ++ [l, M.B.toCombinatorialMap.edgeInv l]) ++
    (M.B.toCombinatorialMap.edgeInv b :: L.reverse.map M.B.toCombinatorialMap.edgeInv) := by
  simp [outerList, hh.UL, hh.UR, hh.LR, hh.LL]

theorem newOuter_eq : (pendPlan M l a b U L).newOuter M = (U ++ [a]) ++
    (M.B.toCombinatorialMap.edgeInv b :: L.reverse.map M.B.toCombinatorialMap.edgeInv) := by
  simp [Plan.newOuter, pendPlan]

theorem rem_iff (d : D) : (pendPlan M l a b U L).rem M d ↔ d = l ∨ d = M.B.toCombinatorialMap.edgeInv l := by
  unfold Plan.rem pendPlan
  simp only [List.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [← h, M.B.toCombinatorialMap.edgeInv_invol]
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h, M.B.toCombinatorialMap.edgeInv_invol]

theorem newOuter_sublist : List.Sublist ((pendPlan M l a b U L).newOuter M) M.outerList := by
  rw [hh.newOuter_eq, hh.outer_eq]
  exact List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)

theorem newOuter_nodup : ((pendPlan M l a b U L).newOuter M).Nodup :=
  hh.isQ.outerList_nodup.sublist hh.newOuter_sublist

theorem newOuter_ne : (pendPlan M l a b U L).newOuter M ≠ [] := by
  rw [hh.newOuter_eq]; simp

theorem junc : Plan.Junc M (pendPlan M l a b U L) := by
  intro e _
  by_cases he : e ∈ (pendPlan M l a b U L).newOuter M
  · have hN : IsCycleList ((pendPlan M l a b U L).newOuter M).formPerm
        ((pendPlan M l a b U L).newOuter M) :=
      isCycleList_formPerm hh.newOuter_nodup hh.newOuter_ne
    have hpsi : (pendPlan M l a b U L).psi M e = ((pendPlan M l a b U L).newOuter M).formPerm e := by
      unfold Plan.psi; rw [if_pos he]
    have hO := hh.isQ.outer_cycle
    rw [hh.outer_eq] at hO
    rw [hh.newOuter_eq] at hN he
    have := junc_of_splice (α := M.B.toCombinatorialMap.edgeInv) hO hN (by simp) (by simp)
      (xl := M.B.toCombinatorialMap.edgeInv l) (xh := l) (X := [l, M.B.toCombinatorialMap.edgeInv l])
      (by simp) (by simp) (M.B.toCombinatorialMap.edgeInv_invol l) e he
    rw [hh.newOuter_eq] at hpsi
    rw [hpsi]
    rcases this with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨M.B.toCombinatorialMap.edgeInv l, (hh.rem_iff _).mpr (Or.inr rfl), h1, h2⟩
  · left; unfold Plan.psi; rw [if_neg he]

theorem newOuter_kept : ∀ d ∈ (pendPlan M l a b U L).newOuter M, ¬ (pendPlan M l a b U L).rem M d := by
  intro d hd hr
  have hnd := hh.isQ.outerList_nodup
  rw [hh.outer_eq] at hnd
  rw [hh.newOuter_eq] at hd
  rw [hh.rem_iff] at hr
  simp only [List.nodup_append, List.mem_append, List.mem_cons] at hnd hd
  obtain ⟨⟨-, -, hAX⟩, -, hAB⟩ := hnd
  have hr' : d = l ∨ d = M.B.toCombinatorialMap.edgeInv l ∨ d ∈ ([] : List D) := by
    rcases hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases hd with hd | hd | hd
  · exact hAX d hd d hr' rfl
  · exact hAB d (Or.inr (by rcases hr with h | h <;> simp [h])) d (Or.inl hd) rfl
  · exact hAB d (Or.inr (by rcases hr with h | h <;> simp [h])) d (Or.inr hd) rfl

end PendHyp

end QMap

end BipolarBusemann

end
