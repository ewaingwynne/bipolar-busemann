module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueIsQ

/-!
# `present (glue M t) = present M + 1` (packet K4b, deliverable 5)

One more present edge after every admissible step: in case (1)(a) the missing edge `UR[0]` becomes present,
in case (1)(b) and (2)(a) the new active edge is present and the other new edges are missing.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
theorem present_eq_sum (M : QMap D) :
    M.present = ∑ d : D, if (M.B.tail d ∧ ¬ M.miss d) then 1 else 0 := by
  classical
  unfold present
  rw [Finset.card_filter]

open Classical in
theorem sum_fin_one {n : ℕ} (hn : 0 < n) (P : Fin (2 * n) → Prop) (hP : ∀ j, P j ↔ j.1 = 0) :
    (∑ j : Fin (2 * n), if P j then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n))]
  · simp [(hP ⟨0, by omega⟩).mpr rfl]
  · intro j _ hj
    have : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    simp [hP, this]
  · intro h0; exact absurd (Finset.mem_univ _) h0

open Classical in
theorem present_glue {M : QMap D} (hM : ∀ d, ¬ M.B.missing d) (h : M.IsQ) (t : Step)
    (ht : M.Adm t) : (glue M hM t).present = M.present + 1 := by
  have hs := present_eq_sum (glue M hM t)
  rw [hs, M.present_eq_sum]
  rw [Fintype.sum_sum_type]
  cases t with
  | east =>
    by_cases hU : M.UR = []
    · have hN : glueN M .east = 1 := glueN_east_b hU
      have e1 : ∀ d : D, ((glue M hM .east).B.tail (Sum.inl d) ∧
          ¬ (glue M hM .east).miss (Sum.inl d)) ↔ (M.B.tail d ∧ ¬ M.miss d) := by
        intro d
        show (M.B.tail d ∧ ¬ glueMiss M .east (Sum.inl d)) ↔ _
        simp [glueMiss, hU]
      have e2 := sum_fin_one (n := glueN M .east) (by omega)
        (fun j => (glue M hM .east).B.tail (Sum.inr j) ∧ ¬ (glue M hM .east).miss (Sum.inr j))
        (by
          intro j
          show (j.1 % 2 = 0 ∧ ¬ glueMiss M .east (Sum.inr j)) ↔ _
          have := j.2
          simp only [glueMiss, Sum.elim_inr, not_false_eq_true, and_true]
          omega)
      beta_reduce at e2
      simp only [e1]
      congr 1
      convert e2 using 3
    · have hN : glueN M .east = 0 := glueN_east_a hU
      obtain ⟨u, tl, hu⟩ := List.exists_cons_of_ne_nil hU
      have huUR : u ∈ M.UR := by simp [hu]
      have hutail : M.B.tail u := h.fwd u (by simp [huUR])
      have humiss : M.miss u := (h.miss_iff u).mpr (Or.inl huUR)
      have hαu : ¬ M.B.tail (M.B.toCombinatorialMap.edgeInv u) :=
        (M.B.tail_iff u (hM u)).mp hutail
      have hαne : M.B.toCombinatorialMap.edgeInv u ≠ u := M.B.toCombinatorialMap.edgeInv_ne u
      have : IsEmpty (Fin (2 * glueN M .east)) := ⟨fun j => by have := j.2; omega⟩
      have e1 : ∀ d : D, (if ((glue M hM .east).B.tail (Sum.inl d) ∧
          ¬ (glue M hM .east).miss (Sum.inl d)) then 1 else 0) =
          (if (M.B.tail d ∧ ¬ M.miss d) then 1 else 0) + (if u = d then 1 else 0) := by
        intro d
        show (if (M.B.tail d ∧ ¬ glueMiss M .east (Sum.inl d)) then 1 else 0) = _
        simp only [glueMiss, Sum.elim_inl, hu, List.head?_cons, Option.some.injEq, Option.map_some]
        by_cases hd : u = d
        · subst hd
          simp [hutail, humiss]
        · by_cases hd2 : M.B.toCombinatorialMap.edgeInv u = d
          · subst hd2
            simp [hαu, hαne.symm]
          · simp [hd, hd2]
      have hz : (∑ a₂ : Fin (2 * glueN M .east),
          if ((glue M hM .east).B.tail (Sum.inr a₂) ∧ ¬ (glue M hM .east).miss (Sum.inr a₂))
          then 1 else 0) = 0 := by
        simp
      rw [hz, Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_add_distrib]
      simp
  | face x y =>
    have e1 : ∀ d : D, ((glue M hM (.face x y)).B.tail (Sum.inl d) ∧
        ¬ (glue M hM (.face x y)).miss (Sum.inl d)) ↔ (M.B.tail d ∧ ¬ M.miss d) := by
      intro d
      exact Iff.rfl
    have e2 := sum_fin_one (n := glueN M (.face x y)) (by simp [glueN])
      (fun j => (glue M hM (.face x y)).B.tail (Sum.inr j) ∧
        ¬ (glue M hM (.face x y)).miss (Sum.inr j))
      (by
        intro j
        show (j.1 % 2 = 0 ∧ ¬ (2 ≤ j.1)) ↔ _
        omega)
    beta_reduce at e2
    simp only [e1]
    congr 1
    convert e2 using 3

end QMap

end BipolarBusemann

end
