/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ExhaustPlane
public import BipolarBusemann.Internal.LocalLimit.BallEmbed
public import BipolarBusemann.Frozen.Local.RFMapOn_ball
public import BipolarBusemann.Frozen.Local.RFMapOn_cls
public import BipolarBusemann.Frozen.Local.RFMapOn_mapIso
public import BipolarBusemann.Frozen.Local.RestrictRel
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instCountableBallClass
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
public import DirectedDistances.Probability.BSLocalCriterionSubspace
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# Compatibility of balls, existence and uniqueness of the plane law (packet LL-B5, deliverable 1)

* `ballCls_ball_succ`: the radius-`r` ball of the radius-`(r+1)` stub ball is the radius-`r` ball;
* `localMap_ball_compat` (`hcompat`): `x.ball (r+1) = y.ball (r+1) → x.ball r = y.ball r`;
* `exists_isPlaneLaw`: the unconditional existence of the law of the whole-plane map
  (`exists_isPlaneLaw_of_compat` with `hcompat` discharged);
* `isPlaneLaw_unique`: two finite measures satisfying `W.IsPlaneLaw` coincide (the cylinders form
  a π-system generating the Borel σ-algebra).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball

open Classical in
/-- The radius-`r` ball of the radius-`(r+1)` stub ball of `A` is the radius-`r` ball of `A`. -/
theorem ballCls_ball_succ {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) :
    ballCls (A.ball (r + 1)) r = ballCls A r := by
  have hKR : A.Keep r ⊆ A.Keep (r + 1) := by
    rintro d (hd | ⟨e, he, rfl⟩)
    · exact Or.inl (Reach_mono A (Nat.le_succ r) hd)
    · exact Or.inr ⟨e, Reach_mono A (Nat.le_succ r) he, rfl⟩
  have hR : A.Reach r ⊆ A.Reach (r + 1) := Reach_mono A (Nat.le_succ r)
  have hrootK : A.root ∈ A.Keep (r + 1) := Or.inl (root_mem_Reach A _)
  let ι : D → {d // d ∈ A.Keep (r + 1)} := fun d =>
    if h : d ∈ A.Keep (r + 1) then ⟨d, h⟩ else ⟨A.root, hrootK⟩
  have hι : ∀ d (h : d ∈ A.Keep (r + 1)), ι d = ⟨d, h⟩ := fun d h => by simp [ι, h]
  have hrotball : ∀ d (h : d ∈ A.Reach (r + 1)) (h' : d ∈ A.Keep (r + 1)),
      (A.ball (r + 1)).rot ⟨d, h'⟩ = ⟨A.rot d, Or.inl ((Reach_rot_iff A _ d).1 h)⟩ := by
    intro d h h'
    simp [RFMapOn.ball, h]
  refine ballCls_eq_of_embed A (A.ball (r + 1)) r ι ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [hι x (hKR hx), hι y (hKR hy)] at hxy
    exact congrArg Subtype.val hxy
  · intro d hd
    have h1 : d ∈ A.Keep (r + 1) := hKR (Or.inl hd)
    have h2 : A.rot d ∈ A.Keep (r + 1) := hKR (Or.inl ((Reach_rot_iff A _ d).1 hd))
    rw [hι _ h2, hι _ h1, hrotball d (hR hd) h1]
  · intro d hd
    have h1 : d ∈ A.Keep (r + 1) := hKR (Or.inl hd)
    have h2 : A.edgeInv d ∈ A.Keep (r + 1) := Or.inl (mem_Reach_succ_self A hd)
    rw [hι _ h2, hι _ h1]
    rfl
  · intro d hd
    rw [hι _ (hKR hd)]; rfl
  · intro d hd
    rw [hι _ (hKR hd)]; rfl
  · rw [hι _ hrootK]; rfl

/-- Two rooted flagged systems with the same class are isomorphic. -/
theorem rfIso_of_cls_eq {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (X : RFMapOn D) (Y : RFMapOn D') (h : X.cls = Y.cls) : Nonempty (RFIso X Y) := by
  obtain ⟨φ⟩ := Quotient.exact h
  exact ⟨((X.mapIso (Fintype.equivFin _)).trans φ).trans (Y.mapIso (Fintype.equivFin _)).symm⟩

open Classical in
/-- **`hcompat`**: `ball r` is a function of `ball (r+1)` on `LocalMap`. -/
theorem localMap_ball_compat (r : ℕ) (x y : LocalMap) (h : x.ball (r + 1) = y.ball (r + 1)) :
    x.ball r = y.ball r := by
  obtain ⟨D, _, _, A, hA1, hA2⟩ := x.2 r
  obtain ⟨D', _, _, B, hB1, hB2⟩ := y.2 r
  have h' : ballCls A (r + 1) = ballCls B (r + 1) := by
    rw [hA2, hB2]; exact h
  obtain ⟨φ⟩ := rfIso_of_cls_eq (A.ball (r + 1)) (B.ball (r + 1)) h'
  change x.1 r = y.1 r
  rw [← hA1, ← hB1, ← ballCls_ball_succ A r, ← ballCls_ball_succ B r]
  exact (ballCls_eq_of_iso _ _ φ r).symm

/-- Unconditional existence of the plane law. -/
theorem exists_isPlaneLaw (W : Weights) :
    ∃ μ : ProbabilityMeasure LocalMap, W.IsPlaneLaw (μ : Measure LocalMap) := by
  obtain ⟨μ, hμ, h⟩ := Exhaust.exists_isPlaneLaw_of_compat W localMap_ball_compat
  exact ⟨⟨μ, hμ⟩, h⟩

/-- The cylinders of `LocalMap` generate its Borel σ-algebra. -/
theorem borel_eq_generateFrom_cylinders :
    (inferInstance : MeasurableSpace LocalMap) = MeasurableSpace.generateFrom
      (DirectedDistances.Probability.localCylinders (fun r (x : LocalMap) => LocalMap.ball r x)) :=
  DirectedDistances.Probability.borel_localClassTopology_eq_generateFrom
    (fun r (x : LocalMap) => LocalMap.ball r x) localMap_ball_compat

/-- **Uniqueness of the plane law.** -/
theorem isPlaneLaw_unique (W : Weights) {μ ν : Measure LocalMap} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : W.IsPlaneLaw μ) (hν : W.IsPlaneLaw ν)
    (hu : μ Set.univ = ν Set.univ) : μ = ν := by
  refine ext_of_generate_finite _ borel_eq_generateFrom_cylinders
    (DirectedDistances.Probability.isPiSystem_localCylinders _ localMap_ball_compat) ?_ hu
  rintro _ ⟨r, c, rfl⟩
  have e : (LocalMap.ball r ⁻¹' {c} : Set LocalMap) = {x : LocalMap | x.ball r = c} := rfl
  rw [e, hμ r c, hν r c]

theorem isPlaneLaw_unique_prob (W : Weights) {μ ν : ProbabilityMeasure LocalMap}
    (hμ : W.IsPlaneLaw (μ : Measure LocalMap)) (hν : W.IsPlaneLaw (ν : Measure LocalMap)) :
    μ = ν := by
  apply Subtype.ext
  exact isPlaneLaw_unique W (μ := (μ : Measure LocalMap)) (ν := (ν : Measure LocalMap)) hμ hν
    (by simp)

end Internal.LocalLimit.Limit

end BipolarBusemann

end
