/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab
public import BipolarBusemann.Internal.CutGlue.RestrictFirstReturn

/-!
# Prop 3.7, restrictions of a stage exist (packet G6b; G3)

`exists_ksub`: for a reachable state `s`, an edge set `D` and a dart `r0` of an edge of `D`, there is a
finite rooted flagged rotation system which is the restriction of `s` to `D` rooted at `r0` (a
`KSub` witness).  Construction: the first-return permutation (`CutGlue.retPerm`) of the rotation of
`kRF s` to the darts of `D`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.CutGlue

theorem rotIter_kRF {s : KState} (hs : KState.Good s) (r0 : Fin (2 * s.E.length))
    (j : ℕ) (d : Fin (2 * s.E.length)) :
    s.rotIter? j d.1 = some (((kRF s hs r0).rot^[j] d)).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [KState.rotIter?, ih, Option.bind_some]
    rw [Function.iterate_succ_apply']
    exact kRF_leftNb hs r0 _

/-- The restriction of a rooted flagged rotation system to an `edgeInv`-closed dart set containing
the root: first-return rotation. -/
def restrRF {D : Type} [Fintype D] [DecidableEq D] (R : RFMapOn D) (S : Set D)
    (hS : ∀ x ∈ S, R.edgeInv x ∈ S) (hr : R.root ∈ S) : RFMapOn S where
  edgeInv := R.edgeInv.subtypePerm (fun x => ⟨fun h => by
    have := hS _ h; rwa [R.inv_invol] at this, fun h => hS x h⟩)
  inv_invol d := Subtype.ext (R.inv_invol d.1)
  inv_ne d h := R.inv_ne d.1 (congrArg Subtype.val h)
  rot := retPerm R.rot S
  missing d := R.missing d.1
  tail d := R.tail d.1
  missing_inv d := R.missing_inv d.1
  tail_missing d h := R.tail_missing d.1 h
  tail_inv d h := R.tail_inv d.1 h
  root := ⟨R.root, hr⟩

theorem exists_ksub {s : KState} (hs : KState.Good s) (D : Set ℕ) {r0 : ℕ}
    (hr0 : r0 < 2 * s.E.length ∧ r0 / 2 ∈ D) :
    ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub s D ∅ r0 A) := by
  set R := kRF s hs ⟨r0, hr0.1⟩ with hR
  set S : Set (Fin (2 * s.E.length)) := {d | d.1 / 2 ∈ D} with hSdef
  have hS : ∀ x ∈ S, R.edgeInv x ∈ S := by
    intro x hx
    show ((R.edgeInv x).1) / 2 ∈ D
    have : (R.edgeInv x).1 = x.1 ^^^ 1 := kRF_edgeInv_val hs ⟨r0, hr0.1⟩ x
    rw [this, KState.xor1_div]; exact hx
  have hroot : R.root ∈ S := hr0.2
  let B := restrRF R S hS hroot
  let f : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S, B.map f, ⟨?_⟩⟩
  let g : S ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgv : ∀ x, (g x).1 = x.1.1 := fun _ => rfl
  refine
    { e := f.symm.trans g
      edgeInv := fun x => ?_
      rot := fun x => ?_
      missing := fun x => ?_
      tail := fun x => ?_
      root := ?_ }
  · show (g (f.symm ((f.permCongr B.edgeInv) x))).1 = (g (f.symm x)).1 ^^^ 1
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, hgv]
    exact kRF_edgeInv_val hs ⟨r0, hr0.1⟩ _
  · set y := f.symm x with hy
    show ∃ m, 0 < m ∧ s.rotIter? m (g y).1 = some (g (f.symm ((f.permCongr B.rot) x))).1 ∧ _
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨h0, h1, h2⟩ := retTime_spec R.rot S y.2
    refine ⟨retTime R.rot S y.1, h0, ?_, ?_⟩
    · rw [hgv, rotIter_kRF hs ⟨r0, hr0.1⟩]
      rfl
    · intro j hj hjk z hz
      have hz1 : s.rotIter? j (g y).1 = some z := hz
      rw [hgv, rotIter_kRF hs ⟨r0, hr0.1⟩] at hz1
      have hz' := Option.some.inj hz1
      rintro ⟨hlt, hmem⟩
      apply h2 j hj hjk
      show (R.rot^[j] y.1).1 / 2 ∈ D
      rw [hz']; exact hmem
  · show (B.map f).missing x = true ↔ _
    show R.missing (f.symm x).1 = true ↔ _
    have hx := edge_missing_iff (s := s) (d := (f.symm x).1.1) (f.symm x).1.2
    simp only [Set.mem_empty_iff_false, false_or, hgv, Equiv.trans_apply]
    show (s.edge ((f.symm x).1.1 / 2)).missing = true ↔ _
    exact hx.symm
  · show (B.map f).tail x = true ↔ _
    show R.tail (f.symm x).1 = true ↔ _
    simp only [hgv, Equiv.trans_apply]
    show decide _ = true ↔ _
    simp only [kRF, decide_eq_true_eq]
    have hm : (B.map f).missing x = (s.edge ((f.symm x).1.1 / 2)).missing := rfl
    rw [hm]
  · show (g (f.symm (f ⟨R.root, hroot⟩))).1 = r0
    simp [hgv]
    rfl

end BipolarBusemann.Internal.Quadrant

end
