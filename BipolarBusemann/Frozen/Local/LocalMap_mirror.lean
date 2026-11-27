/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.Local.RFMapOn_Reach
public import BipolarBusemann.Frozen.Local.RFMapOn_Keep
public import BipolarBusemann.Frozen.Local.RFMapOn_ball
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.RFIso_symm
public import BipolarBusemann.Frozen.Local.RFIso_trans
public import BipolarBusemann.Frozen.Local.RFMapOn_map
public import BipolarBusemann.Frozen.Local.RFMapOn_mapIso
public import BipolarBusemann.Frozen.Local.rfSetoid
public import BipolarBusemann.Frozen.Local.BallClass
public import BipolarBusemann.Frozen.Local.RFMapOn_cls
public import BipolarBusemann.Frozen.Local.ballCls
public import BipolarBusemann.Frozen.Local.RestrictRel
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror
public import BipolarBusemann.Frozen.Local.BallClass_mirror

/-!
# `LocalMap.mirror`: The mirror image of a rooted locally finite map, ball by ball
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The mirror image of a rooted locally finite map, ball by ball (Lemma 2.14, AUTO-4,
`paper.txt:L1066-1075`): `rot` is replaced by `rot⁻¹`, so that `x.mirror.ball r = (x.ball r).mirror`.  The
compatibility of the mirrored balls uses that the radius-`r` ball of the mirror image is the mirror image of the
ball (the set of darts at vertices within distance `r` is unchanged by inverting the rotation). -/
def LocalMap.mirror (x : LocalMap) : LocalMap :=
  ⟨fun r => BallClass.mirror (x.1 r), fun r => by
    have key : ∀ (D : Type) [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ),
        ballCls A.mirror r = BallClass.mirror (ballCls A r) := by
      intro D _ _ A r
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
    obtain ⟨D, _, _, A, h1, h2⟩ := x.2 r
    exact ⟨D, inferInstance, inferInstance, A.mirror, by rw [key, h1], by rw [key, h2]⟩⟩

end BipolarBusemann

end

end
