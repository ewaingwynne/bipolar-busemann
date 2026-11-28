module

public import Mathlib
public import BipolarBusemann.Frozen.Local.ballCls
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.RFIso_mirror
public import BipolarBusemann.Frozen.Local.BallClass_mirror

/-!
# Mirror and balls: extracted ingredients of `ballCls_mirror` (packet LL-T4a)

The proof of `ballCls_mirror` (`Internal/Mirror/Local.lean`) contains inline the facts below; here they are
available as lemmas.

* `RFMapOn.Reach_mirror`: `A.mirror.Reach s = A.Reach s`;
* `RFMapOn.Keep_mirror`: `A.mirror.Keep r = A.Keep r`;
* `RFMapOn.ballMirrorIso`: an isomorphism `A.mirror.ball r ≅ (A.ball r).mirror`.
-/

@[expose] public section

namespace BipolarBusemann

variable {D : Type} [Fintype D] [DecidableEq D]

theorem RFMapOn.Reach_mirror (A : RFMapOn D) (s : ℕ) : A.mirror.Reach s = A.Reach s := by
  induction s with
  | zero =>
    change {d | A.rot⁻¹.SameCycle A.root d} = {d | A.rot.SameCycle A.root d}
    simp only [Equiv.Perm.sameCycle_inv]
  | succ s ih =>
    change A.mirror.Reach s ∪ {d | ∃ e ∈ A.mirror.Reach s, A.rot⁻¹.SameCycle (A.edgeInv e) d} =
      A.Reach s ∪ {d | ∃ e ∈ A.Reach s, A.rot.SameCycle (A.edgeInv e) d}
    rw [ih]
    simp only [Equiv.Perm.sameCycle_inv]

theorem RFMapOn.Keep_mirror (A : RFMapOn D) (r : ℕ) : A.mirror.Keep r = A.Keep r := by
  change A.mirror.Reach r ∪ A.edgeInv '' A.mirror.Reach r = A.Reach r ∪ A.edgeInv '' A.Reach r
  rw [A.Reach_mirror]

open Classical in
/-- The ball of the mirror is isomorphic to the mirror of the ball (identity on the common dart set). -/
def RFMapOn.ballMirrorIso (A : RFMapOn D) (r : ℕ) : RFIso (A.mirror.ball r) (A.ball r).mirror :=
  have rotVal : ∀ (B : RFMapOn D) (d : {d // d ∈ B.Keep r}),
      ((B.ball r).rot d).1 = if d.1 ∈ B.Reach r then B.rot d.1 else d.1 := by
    intro B d
    by_cases h : d.1 ∈ B.Reach r <;> simp [RFMapOn.ball, h]
  have rotSymmVal : ∀ (B : RFMapOn D) (d : {d // d ∈ B.Keep r}),
      ((B.ball r).rot.symm d).1 = if d.1 ∈ B.Reach r then B.rot.symm d.1 else d.1 := by
    intro B d
    by_cases h : d.1 ∈ B.Reach r <;> simp [RFMapOn.ball, h]
  { e := Equiv.subtypeEquivRight (fun d => by rw [A.Keep_mirror])
    edgeInv := fun d => Subtype.ext rfl
    rot := fun d => by
      apply Subtype.ext
      change ((A.mirror.ball r).rot d).1 = (((A.ball r).rot).symm
        ((Equiv.subtypeEquivRight (fun d => by rw [A.Keep_mirror]) : _ ≃ _) d)).1
      rw [rotVal A.mirror d, rotSymmVal A, A.Reach_mirror]
      rfl
    missing := fun d => rfl
    tail := fun d => rfl
    root := rfl }

end BipolarBusemann

end
