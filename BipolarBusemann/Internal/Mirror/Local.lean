/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Local.LocalMap_mirror
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.LocalMap_ofRooted
public import BipolarBusemann.Frozen.Local.instTopologicalSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap

/-!
# `LocalMap.mirror` is an involutive homeomorphism commuting with balls (packet LL-C2)

Convention (frozen): `LocalMap.mirror` inverts `rot` ball by ball and keeps `edgeInv`, the flags and the
root.

* `ballCls_mirror`: `ballCls A.mirror r = BallClass.mirror (ballCls A r)` for a finite rooted flagged map;
* `LocalMap.mirror_ofRooted`: `(ofRooted A).mirror = ofRooted A.mirror`;
* `LocalMap.ball_mirror`: `x.mirror.ball r = BallClass.mirror (x.ball r)`;
* `LocalMap.mirror_mirror`: involution;
* `LocalMap.mirrorHomeo : LocalMap ≃ₜ LocalMap`, `LocalMap.continuous_mirror`,
  `LocalMap.measurable_mirror`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.Probability

namespace BipolarBusemann

theorem ballCls_mirror {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) :
    ballCls A.mirror r = BallClass.mirror (ballCls A r) := by
  classical
  have clsIso : ∀ {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
      (X : RFMapOn D) (Y : RFMapOn D') (h : RFIso X Y), X.cls = Y.cls := by
    intro D D' _ _ _ _ X Y h
    exact Quotient.sound ⟨((X.mapIso (Fintype.equivFin _)).symm.trans (h.trans (Y.mapIso (Fintype.equivFin _))))⟩
  have hm : ∀ {D : Type} [Fintype D] [DecidableEq D] (X : RFMapOn D),
      BallClass.mirror X.cls = X.mirror.cls := by
    intro D _ _ X
    exact Quotient.sound ⟨⟨Equiv.refl _, fun _ => rfl,
      fun d => by
        show (Equiv.permCongr (Fintype.equivFin D) X.rot)⁻¹ d = (Fintype.equivFin D) (X.rot⁻¹ ((Fintype.equivFin D).symm d))
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        simp [Equiv.permCongr_apply],
      fun _ => rfl, fun _ => rfl, rfl⟩⟩
  have hR : ∀ s, A.mirror.Reach s = A.Reach s := by
    intro s
    induction s with
    | zero =>
      show {d | A.rot⁻¹.SameCycle A.root d} = {d | A.rot.SameCycle A.root d}
      simp only [Equiv.Perm.sameCycle_inv]
    | succ s ih =>
      show A.mirror.Reach s ∪ {d | ∃ e ∈ A.mirror.Reach s, A.rot⁻¹.SameCycle (A.edgeInv e) d} =
        A.Reach s ∪ {d | ∃ e ∈ A.Reach s, A.rot.SameCycle (A.edgeInv e) d}
      rw [ih]
      simp only [Equiv.Perm.sameCycle_inv]
  have hK : A.mirror.Keep r = A.Keep r := by
    show A.mirror.Reach r ∪ A.edgeInv '' A.mirror.Reach r = A.Reach r ∪ A.edgeInv '' A.Reach r
    rw [hR]
  have rotVal : ∀ (B : RFMapOn D) (d : {d // d ∈ B.Keep r}),
      ((B.ball r).rot d).1 = if d.1 ∈ B.Reach r then B.rot d.1 else d.1 := by
    intro B d
    by_cases h : d.1 ∈ B.Reach r <;> simp [RFMapOn.ball, h]
  have rotSymmVal : ∀ (B : RFMapOn D) (d : {d // d ∈ B.Keep r}),
      ((B.ball r).rot.symm d).1 = if d.1 ∈ B.Reach r then B.rot.symm d.1 else d.1 := by
    intro B d
    by_cases h : d.1 ∈ B.Reach r <;> simp [RFMapOn.ball, h]
  let e : {d // d ∈ A.mirror.Keep r} ≃ {d // d ∈ A.Keep r} :=
    Equiv.subtypeEquivRight (fun d => by rw [hK])
  have iso : RFIso (A.mirror.ball r) ((A.ball r).mirror) :=
    { e := e
      edgeInv := fun d => Subtype.ext rfl
      rot := fun d => by
        apply Subtype.ext
        show ((A.mirror.ball r).rot d).1 = (((A.ball r).rot).symm (e d)).1
        rw [rotVal A.mirror d, rotSymmVal A (e d), hR]
        rfl
      missing := fun d => rfl
      tail := fun d => rfl
      root := rfl }
  show (A.mirror.ball r).cls = BallClass.mirror ((A.ball r).cls)
  rw [hm, clsIso _ _ iso]

theorem RFMapOn.mirror_mirror {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) :
    A.mirror.mirror = A := by
  cases A
  simp [RFMapOn.mirror]

theorem BallClass.mirror_mirror (b : BallClass) : b.mirror.mirror = b := by
  induction b using Quotient.inductionOn with
  | _ A =>
    obtain ⟨N, A⟩ := A
    exact congrArg (Quotient.mk rfSetoid) (Sigma.ext rfl (heq_of_eq (RFMapOn.mirror_mirror A)))

theorem LocalMap.ball_mirror (x : LocalMap) (r : ℕ) :
    x.mirror.ball r = BallClass.mirror (x.ball r) := rfl

theorem LocalMap.mirror_ofRooted {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) :
    (LocalMap.ofRooted A).mirror = LocalMap.ofRooted A.mirror := by
  apply Subtype.ext
  funext r
  exact (ballCls_mirror A r).symm

theorem LocalMap.mirror_mirror (x : LocalMap) : x.mirror.mirror = x :=
  Subtype.ext (funext fun r => BallClass.mirror_mirror (x.1 r))

/-- `LocalMap.mirror` as an involutive equivalence. -/
def LocalMap.mirrorEquiv : LocalMap ≃ LocalMap where
  toFun := LocalMap.mirror
  invFun := LocalMap.mirror
  left_inv := LocalMap.mirror_mirror
  right_inv := LocalMap.mirror_mirror

theorem LocalMap.continuous_mirror : Continuous LocalMap.mirror := by
  refine continuous_generateFrom_iff.2 ?_
  rintro t ⟨r, c, rfl⟩
  have : LocalMap.mirror ⁻¹' (LocalMap.ball r ⁻¹' {c}) = LocalMap.ball r ⁻¹' {BallClass.mirror c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, LocalMap.ball_mirror]
    constructor
    · intro h; rw [← h, BallClass.mirror_mirror]
    · intro h; rw [h, BallClass.mirror_mirror]
  rw [this]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨r, BallClass.mirror c, rfl⟩

/-- `LocalMap.mirror` as a homeomorphism of the local topology. -/
def LocalMap.mirrorHomeo : LocalMap ≃ₜ LocalMap where
  toEquiv := LocalMap.mirrorEquiv
  continuous_toFun := LocalMap.continuous_mirror
  continuous_invFun := LocalMap.continuous_mirror

theorem LocalMap.measurable_mirror : Measurable LocalMap.mirror :=
  LocalMap.continuous_mirror.measurable

end BipolarBusemann

end

end
