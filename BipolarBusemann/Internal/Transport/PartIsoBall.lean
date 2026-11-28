module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.PropsBall
public import BipolarBusemann.Internal.Transport.PartIso
public import BipolarBusemann.Frozen.Local.RFMapOn_cls
public import BipolarBusemann.Frozen.Local.RFIso_symm
public import BipolarBusemann.Frozen.Local.RFIso_trans
public import BipolarBusemann.Frozen.Local.RFMapOn_mapIso

/-!
# Equal ball classes give a partial isomorphism (packet LL-T4a)

`exists_partIso_of_ballCls_eq`: if `ballCls B r = ballCls A r` then there is `ι` with `PartIso A B r ι`
(the converse of `PartIso.ballCls_eq`).  The proof extracts an isomorphism of the balls from the equality of
classes and shows that isomorphisms preserve `Reach` and that the `Reach r` of a ball is the set of its
darts in `A.Reach r`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball Internal.LocalLimit.PropsBall

section Reach

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- Isomorphisms preserve `Reach`. -/
theorem RFIso.mem_Reach_iff {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) (j : ℕ) (d : D) :
    h.e d ∈ B.Reach j ↔ d ∈ A.Reach j := by
  induction j generalizing d with
  | zero =>
    change B.rot.SameCycle B.root (h.e d) ↔ A.rot.SameCycle A.root d
    rw [← h.root, ← h.sameCycle_iff]
  | succ j ih =>
    change (h.e d ∈ B.Reach j ∨ ∃ e ∈ B.Reach j, B.rot.SameCycle (B.edgeInv e) (h.e d)) ↔
      (d ∈ A.Reach j ∨ ∃ e ∈ A.Reach j, A.rot.SameCycle (A.edgeInv e) d)
    rw [ih]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨e', he', hc⟩
      obtain ⟨e, rfl⟩ := h.e.surjective e'
      refine ⟨e, (ih e).1 he', ?_⟩
      rw [h.sameCycle_iff, h.edgeInv]
      exact hc
    · rintro ⟨e, he, hc⟩
      refine ⟨h.e e, (ih e).2 he, ?_⟩
      rw [← h.edgeInv, ← h.sameCycle_iff]
      exact hc

end Reach

section Ball

variable {D : Type} [Fintype D] [DecidableEq D]

open Classical in
/-- For `j ≤ r`, the `j`-th reach of the radius-`r` ball is the preimage of `A.Reach j`. -/
theorem ball_mem_Reach_iff (A : RFMapOn D) (r : ℕ) :
    ∀ j ≤ r, ∀ x : {d // d ∈ A.Keep r}, x ∈ (A.ball r).Reach j ↔ x.1 ∈ A.Reach j := by
  intro j
  induction j with
  | zero =>
    intro _ x
    change (A.ball r).rot.SameCycle (A.ball r).root x ↔ A.rot.SameCycle A.root x.1
    exact ball_sameCycle_iff A r (root_mem_Reach A r) x
  | succ j ih =>
    intro hj x
    have ih' := ih (by omega)
    change (x ∈ (A.ball r).Reach j ∨ ∃ e ∈ (A.ball r).Reach j,
        (A.ball r).rot.SameCycle ((A.ball r).edgeInv e) x) ↔
      (x.1 ∈ A.Reach j ∨ ∃ e ∈ A.Reach j, A.rot.SameCycle (A.edgeInv e) x.1)
    rw [ih']
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨e, he, hc⟩
      rw [ih'] at he
      have hed : A.edgeInv e.1 ∈ A.Reach r := Reach_mono A hj (mem_Reach_succ_self A he)
      exact ⟨e.1, he, (ball_sameCycle_iff A r (x0 := (A.ball r).edgeInv e) hed x).1 hc⟩
    · rintro ⟨e, he, hc⟩
      have heK : e ∈ A.Keep r := Or.inl (Reach_mono A (by omega) he)
      have hed : A.edgeInv e ∈ A.Reach r := Reach_mono A hj (mem_Reach_succ_self A he)
      refine ⟨⟨e, heK⟩, (ih' ⟨e, heK⟩).2 he, ?_⟩
      exact (ball_sameCycle_iff A r (x0 := (A.ball r).edgeInv ⟨e, heK⟩) hed x).2 hc

open Classical in
/-- **Converse of `PartIso.ballCls_eq`**: equal ball classes give a partial isomorphism. -/
theorem exists_partIso_of_ballCls_eq {D' : Type} [Fintype D'] [DecidableEq D'] {A : RFMapOn D}
    {B : RFMapOn D'} {r : ℕ} (h : ballCls B r = ballCls A r) : ∃ ι : D → D', PartIso A B r ι := by
  have hq := Quotient.exact h
  obtain ⟨φ0⟩ := hq
  let ψ : RFIso (A.ball r) (B.ball r) :=
    (((A.ball r).mapIso (Fintype.equivFin _)).trans φ0.symm).trans
      ((B.ball r).mapIso (Fintype.equivFin _)).symm
  have memR : ∀ x : {d // d ∈ A.Keep r}, (ψ.e x).1 ∈ B.Reach r ↔ x.1 ∈ A.Reach r := by
    intro x
    rw [← ball_mem_Reach_iff B r r le_rfl, ψ.mem_Reach_iff, ball_mem_Reach_iff A r r le_rfl]
  let ι : D → D' := fun d => if hd : d ∈ A.Keep r then (ψ.e ⟨d, hd⟩).1 else B.root
  have hι : ∀ (d : D) (hd : d ∈ A.Keep r), ι d = (ψ.e ⟨d, hd⟩).1 := fun d hd => by simp [ι, hd]
  refine ⟨ι, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx y hy hxy
    rw [hι x hx, hι y hy] at hxy
    have := ψ.e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · intro d hd
    have hd' : A.rot d ∈ A.Reach r := (Reach_rot_iff A r d).1 hd
    have e1 : (A.ball r).rot ⟨d, Or.inl hd⟩ = ⟨A.rot d, Or.inl hd'⟩ :=
      Subtype.ext (ball_rot_of_mem A r (x := ⟨d, Or.inl hd⟩) hd)
    rw [hι _ (Or.inl hd'), hι _ (Or.inl hd), ← e1, ψ.rot]
    exact ball_rot_of_mem B r (x := ψ.e ⟨d, Or.inl hd⟩) ((memR _).2 hd)
  · intro d hd
    have e1 : (A.ball r).edgeInv ⟨d, Or.inl hd⟩ = ⟨A.edgeInv d, PartIso.edgeInv_mem_keep A hd⟩ := rfl
    rw [hι _ (PartIso.edgeInv_mem_keep A hd), hι _ (Or.inl hd), ← e1, ψ.edgeInv]
    rfl
  · intro d hd
    rw [hι d hd]
    exact (ψ.missing ⟨d, hd⟩).symm
  · intro d hd
    rw [hι d hd]
    exact (ψ.tail ⟨d, hd⟩).symm
  · have := ψ.root
    rw [hι _ (Or.inl (root_mem_Reach A r))]
    exact congrArg Subtype.val this

end Ball

end BipolarBusemann

end
