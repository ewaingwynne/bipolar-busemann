module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cycles

/-!
# Faces as cycles of a partition (packet K8, helper for the face census)

For a partition `cs` of `range N` into nonempty cycles and `σ = phiPerm hp`, the `σ`-orbits are in
bijection with the lists of `cs`: `Quotient.mk d` is the orbit of the list containing `d`
(`card_quot_filter`).  Also `card_getElem_eq_count`: the number of positions of a list holding a given
value is its count.
-/

@[expose] public section

namespace BipolarBusemann

namespace Cor26

theorem card_getElem_eq_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    Nat.card {j : Fin l.length // l[j] = x} = l.count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at ih ⊢
    rw [Finset.card_filter]
    refine (Fin.sum_univ_succ (n := l.length)
      (fun i : Fin (l.length + 1) => if (a :: l)[i] = x then 1 else 0)).trans ?_
    rw [List.count_cons, ← ih, Finset.card_filter]
    simp [add_comm, beq_iff_eq]
    by_cases hax : a = x <;> simp [hax]

section Quot

variable {cs : List (List ℕ)} {N : ℕ}

/-- The first dart of the `i`-th cycle. -/
def cycRep (hp : cs.flatten.Perm (List.range N)) (hne : ∀ l ∈ cs, l ≠ []) (i : Fin cs.length) :
    Fin N :=
  ⟨(cs[i.1])[0]'(List.length_pos_iff.mpr (hne _ (List.getElem_mem i.2))),
    CycPart.lt_of_cyc hp (List.getElem_mem i.2) (List.getElem_mem _)⟩

theorem cycRep_mem (hp : cs.flatten.Perm (List.range N)) (hne : ∀ l ∈ cs, l ≠ [])
    (i : Fin cs.length) : (cycRep hp hne i).1 ∈ cs[i.1] := List.getElem_mem _

theorem mk_cycRep_eq_iff (hp : cs.flatten.Perm (List.range N)) (hne : ∀ l ∈ cs, l ≠ [])
    (i : Fin cs.length) (d : Fin N) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid (CycPart.phiPerm hp)) d =
      Quotient.mk _ (cycRep hp hne i)) ↔ d.1 ∈ cs[i.1] := by
  constructor
  · intro h
    have hsc : (CycPart.phiPerm hp).SameCycle d (cycRep hp hne i) := Quotient.exact h
    exact CycPart.mem_of_sameCycle hp (List.getElem_mem i.2) (cycRep_mem hp hne i) hsc.symm
  · intro h
    exact Quotient.sound (CycPart.sameCycle_of_mem hp (List.getElem_mem i.2) h (cycRep_mem hp hne i))

theorem cycRep_injective (hp : cs.flatten.Perm (List.range N)) (hne : ∀ l ∈ cs, l ≠ []) :
    Function.Injective fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid (CycPart.phiPerm hp))
      (cycRep hp hne i) := by
  intro i j hij
  have hnd : cs.flatten.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hpw := (List.nodup_flatten.mp hnd).2
  have hb : (cycRep hp hne j).1 ∈ cs[i.1] := (mk_cycRep_eq_iff hp hne i _).mp hij.symm
  by_contra hne'
  have hij' : i.1 ≠ j.1 := fun h => hne' (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt) hb (cycRep_mem hp hne j)
  · exact (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hlt) (cycRep_mem hp hne j) hb

/-- Classes of `phiPerm` having a dart with a property `P` correspond to the lists of `cs` having a
dart with the property. -/
theorem card_quot_filter (hp : cs.flatten.Perm (List.range N)) (hne : ∀ l ∈ cs, l ≠ [])
    (σ : Equiv.Perm (Fin N)) (hσ : σ = CycPart.phiPerm hp) (P : Fin N → Prop) :
    Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid σ) //
        ∃ d, Quotient.mk _ d = q ∧ P d} =
      Nat.card {i : Fin cs.length // ∃ d : Fin N, d.1 ∈ cs[i.1] ∧ P d} := by
  subst hσ
  symm
  refine Nat.card_eq_of_bijective
    (fun i => ⟨Quotient.mk _ (cycRep hp hne i.1), i.2.choose, ?_, i.2.choose_spec.2⟩) ⟨?_, ?_⟩
  · exact (mk_cycRep_eq_iff hp hne i.1 _).mpr i.2.choose_spec.1
  · intro i j hij
    exact Subtype.ext (cycRep_injective hp hne (congrArg Subtype.val hij))
  · rintro ⟨q, d, hd, hP⟩
    obtain ⟨l, hl, hdl⟩ := CycPart.exists_cyc hp d.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨⟨⟨i, hi⟩, d, hdl, hP⟩, Subtype.ext ?_⟩
    simp only
    rw [← hd]
    exact ((mk_cycRep_eq_iff hp hne ⟨i, hi⟩ d).mpr hdl).symm

end Quot

end Cor26

end BipolarBusemann

end
