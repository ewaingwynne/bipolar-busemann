module

public import Mathlib
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.RFIso_symm

/-!
# Rotation-system selectors and their mirror equivariance (packet LL-T4a)

* `RFMapOn.isLeftOut`, `isRightOut`, `isLeftIn`, `isRightIn`: the four dart predicates of the
  leftmost / rightmost out- and in-edge selectors, read in the rotation system;
* `RFMapOn.IsSel`: `d` is the unique dart of the vertex (rotation orbit) of `d0` satisfying a predicate;
* `RFMapOn.isLeftOut_mirror` etc.: the mirror exchanges left and right;
* `RFMapOn.isSel_mirror`: the same for `IsSel` (four forms);
* `RFIso.isSel_iff`: `IsSel` is invariant under isomorphisms.
-/

@[expose] public section

namespace BipolarBusemann

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- `d` is a tail dart whose rotation successor is not a tail dart (or is `d`). -/
def RFMapOn.isLeftOut (A : RFMapOn D) (d : D) : Bool :=
  A.tail d && (A.rot d == d || !A.tail (A.rot d))

/-- `d` is a tail dart whose rotation predecessor is not a tail dart (or is `d`). -/
def RFMapOn.isRightOut (A : RFMapOn D) (d : D) : Bool :=
  A.tail d && (A.rot⁻¹ d == d || !A.tail (A.rot⁻¹ d))

/-- `d` is a head dart whose rotation predecessor is not a head dart (or is `d`). -/
def RFMapOn.isLeftIn (A : RFMapOn D) (d : D) : Bool :=
  A.tail (A.edgeInv d) && (A.rot⁻¹ d == d || !A.tail (A.edgeInv (A.rot⁻¹ d)))

/-- `d` is a head dart whose rotation successor is not a head dart (or is `d`). -/
def RFMapOn.isRightIn (A : RFMapOn D) (d : D) : Bool :=
  A.tail (A.edgeInv d) && (A.rot d == d || !A.tail (A.edgeInv (A.rot d)))

/-- `d` is the unique dart satisfying `p A` in the rotation orbit (the vertex) of `d0`. -/
def RFMapOn.IsSel (A : RFMapOn D) (p : RFMapOn D → D → Bool) (d0 d : D) : Prop :=
  A.rot.SameCycle d0 d ∧ p A d = true ∧ ∀ d', A.rot.SameCycle d0 d' → p A d' = true → d' = d

theorem RFMapOn.isLeftOut_mirror (A : RFMapOn D) : A.mirror.isLeftOut = A.isRightOut := by
  funext d; simp [RFMapOn.isLeftOut, RFMapOn.isRightOut, RFMapOn.mirror]

theorem RFMapOn.isRightOut_mirror (A : RFMapOn D) : A.mirror.isRightOut = A.isLeftOut := by
  funext d; simp [RFMapOn.isLeftOut, RFMapOn.isRightOut, RFMapOn.mirror]

theorem RFMapOn.isLeftIn_mirror (A : RFMapOn D) : A.mirror.isLeftIn = A.isRightIn := by
  funext d; simp [RFMapOn.isLeftIn, RFMapOn.isRightIn, RFMapOn.mirror]

theorem RFMapOn.isRightIn_mirror (A : RFMapOn D) : A.mirror.isRightIn = A.isLeftIn := by
  funext d; simp [RFMapOn.isLeftIn, RFMapOn.isRightIn, RFMapOn.mirror]

theorem RFMapOn.mirror_rot_sameCycle (A : RFMapOn D) (a b : D) :
    A.mirror.rot.SameCycle a b ↔ A.rot.SameCycle a b := by
  change A.rot⁻¹.SameCycle a b ↔ _
  exact Equiv.Perm.sameCycle_inv

/-- Mirror equivariance of `IsSel`, for a predicate transformed by `mirror`. -/
theorem RFMapOn.isSel_mirror_gen (A : RFMapOn D) {p q : RFMapOn D → D → Bool}
    (hpq : p A.mirror = q A) (d0 d : D) : A.mirror.IsSel p d0 d ↔ A.IsSel q d0 d := by
  unfold RFMapOn.IsSel
  simp only [RFMapOn.mirror_rot_sameCycle, hpq]

theorem RFMapOn.isSel_mirror (A : RFMapOn D) (d0 d : D) :
    A.mirror.IsSel RFMapOn.isLeftOut d0 d ↔ A.IsSel RFMapOn.isRightOut d0 d :=
  A.isSel_mirror_gen A.isLeftOut_mirror d0 d

theorem RFMapOn.isSel_mirror_rightOut (A : RFMapOn D) (d0 d : D) :
    A.mirror.IsSel RFMapOn.isRightOut d0 d ↔ A.IsSel RFMapOn.isLeftOut d0 d :=
  A.isSel_mirror_gen A.isRightOut_mirror d0 d

theorem RFMapOn.isSel_mirror_leftIn (A : RFMapOn D) (d0 d : D) :
    A.mirror.IsSel RFMapOn.isLeftIn d0 d ↔ A.IsSel RFMapOn.isRightIn d0 d :=
  A.isSel_mirror_gen A.isLeftIn_mirror d0 d

theorem RFMapOn.isSel_mirror_rightIn (A : RFMapOn D) (d0 d : D) :
    A.mirror.IsSel RFMapOn.isRightIn d0 d ↔ A.IsSel RFMapOn.isLeftIn d0 d :=
  A.isSel_mirror_gen A.isRightIn_mirror d0 d

theorem RFIso.sameCycle_map {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) {a b : D}
    (hab : A.rot.SameCycle a b) : B.rot.SameCycle (h.e a) (h.e b) := by
  have key : ∀ i : ℕ, h.e ((A.rot ^ i) a) = (B.rot ^ i) (h.e a) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, h.rot, ih]
  obtain ⟨i, -, hi⟩ := hab.exists_pow_eq'
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast, ← key i, hi]

theorem RFIso.sameCycle_iff {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) (a b : D) :
    A.rot.SameCycle a b ↔ B.rot.SameCycle (h.e a) (h.e b) := by
  refine ⟨h.sameCycle_map, fun hb => ?_⟩
  have := h.symm.sameCycle_map hb
  simpa [RFIso.symm] using this

/-- `IsSel` is invariant under isomorphisms of rooted flagged maps. -/
theorem RFIso.isSel_iff {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B)
    {p : RFMapOn D → D → Bool} {q : RFMapOn D' → D' → Bool}
    (hpq : ∀ d, q B (h.e d) = p A d) (d0 d : D) :
    A.IsSel p d0 d ↔ B.IsSel q (h.e d0) (h.e d) := by
  unfold RFMapOn.IsSel
  rw [← h.sameCycle_iff, hpq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H d' hd' hq => ?_, fun H d' hd' hp => ?_⟩)
  · obtain ⟨x, rfl⟩ := h.e.surjective d'
    rw [hpq] at hq
    exact congrArg h.e (H x ((h.sameCycle_iff _ _).2 hd') hq)
  · exact h.e.injective (H (h.e d') ((h.sameCycle_iff _ _).1 hd') (by rw [hpq]; exact hp))

end BipolarBusemann

end
