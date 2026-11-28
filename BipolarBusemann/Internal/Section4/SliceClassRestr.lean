module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Restrict

/-!
# Restrictions of maps with missing edges (packet B8b, finding 7)

`CutGlue.exists_restriction` assumes `∀ d, ¬ M.missing d`.  The slices `G_k`, `k ≤ 0`, contain missing
lower-left edges, so the existence statement is generalised: the restriction keeps the flags
(`IsRestriction` already says `M'.missing d ↔ M.missing (ι d)`).  The extra field `missing_outer` of
`DirectedMapWithMissing` becomes a hypothesis `MissingOuterS`: every missing dart of the dart set lies, or
has its reverse lying, on the face of the marked dart *in the restriction*.

* `restrictCM`, `restrictMapM`: the restriction with flags;
* `exists_restriction_missing`: existence with the marked dart prescribed.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (S : Set (Fin N))
  (hS : ∀ x ∈ S, M.edgeInv x ∈ S)

/-- The combinatorial map of the restriction. -/
def restrictCM : CombinatorialMap (Fin (restrictSize S)) where
  edgeInv := (restrictNum S).permCongr (restrictAlpha M S hS)
  edgeInv_invol d := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have : restrictAlpha M S hS (restrictAlpha M S hS ((restrictNum S).symm d)) =
        (restrictNum S).symm d := Subtype.ext (by simp [M.edgeInv_invol])
    rw [this]; simp
  edgeInv_ne d := by
    intro h
    simp only [Equiv.permCongr_apply] at h
    have h2 := (Equiv.eq_symm_apply _).mpr (by simpa using h)
    exact M.edgeInv_ne _ (by simpa using congrArg Subtype.val h2)
  rot := (restrictNum S).permCongr (retPerm M.rot S)

/-- The face permutation of the restriction, on the subtype `S`. -/
def restrictFaceS : Equiv.Perm S := (retPerm M.rot S)⁻¹ * restrictAlpha M S hS

theorem restrictCM_faceSucc (x : S) :
    (restrictNum S) (restrictFaceS M S hS x) = (restrictCM M S hS).faceSucc (restrictNum S x) := by
  simp only [restrictFaceS, restrictCM, CombinatorialMap.faceSucc, Equiv.Perm.mul_apply]
  apply (restrictNum S).symm.injective
  simp [Equiv.permCongr_apply, Equiv.Perm.inv_def]
  apply (retPerm M.rot S).injective
  rw [Equiv.apply_symm_apply]
  have h : (restrictNum S).permCongr (retPerm M.rot S) (Equiv.symm ((restrictNum S).permCongr (retPerm M.rot S)) (restrictNum S (restrictAlpha M S hS x))) = restrictNum S (restrictAlpha M S hS x) := Equiv.apply_symm_apply _ _
  rw [Equiv.permCongr_apply] at h
  have h2 := congrArg (restrictNum S).symm h
  simpa using h2.symm

variable (o : Fin N) (ho : o ∈ S)

/-- The outer-face condition for the missing darts of `S`: each lies (or has its reverse lying) on the face
of the marked dart in the restriction. -/
def MissingOuterS : Prop :=
  ∀ (d : Fin N) (hd : d ∈ S), M.missing d →
    (restrictFaceS M S hS).SameCycle ⟨o, ho⟩ ⟨d, hd⟩ ∨
      (restrictFaceS M S hS).SameCycle ⟨o, ho⟩ ⟨M.edgeInv d, hS d hd⟩

variable (hout : MissingOuterS M S hS o ho)

/-- The restriction of `M` to the `edgeInv`-closed dart set `S`, with flags and marked dart `o ∈ S`. -/
def restrictMapM : DirectedMapWithMissing (Fin (restrictSize S)) where
  toCombinatorialMap := restrictCM M S hS
  missing := fun i => M.missing ((restrictNum S).symm i).1
  missing_edgeInv := fun i => by
    simp only [restrictCM, Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictAlpha_val]
    exact M.missing_edgeInv _
  tail := fun i => M.tail ((restrictNum S).symm i).1
  tail_iff := by
    intro d hd
    simp only [restrictCM, Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictAlpha_val]
    exact M.tail_iff _ hd
  tail_missing := fun i h => M.tail_missing _ h
  outer := restrictNum S ⟨o, ho⟩
  missing_outer := by
    intro i hi
    have key : ∀ a b : S, (restrictFaceS M S hS).SameCycle a b ↔
        (restrictCM M S hS).faceSucc.SameCycle (restrictNum S a) (restrictNum S b) := fun a b =>
      sameCycle_iff_of_semiconj (restrictNum S) _ _ (restrictCM_faceSucc M S hS) a b
    set d := ((restrictNum S).symm i) with hd
    have hid : i = restrictNum S d := by simp [hd]
    rcases hout d.1 d.2 hi with h | h
    · left
      show (restrictCM M S hS).faceSucc.SameCycle (restrictNum S ⟨o, ho⟩) i
      rw [hid]; exact (key _ _).1 h
    · right
      show (restrictCM M S hS).faceSucc.SameCycle (restrictNum S ⟨o, ho⟩)
        ((restrictCM M S hS).edgeInv i)
      have : (restrictCM M S hS).edgeInv i = restrictNum S ⟨M.edgeInv d.1, hS d.1 d.2⟩ := by
        rw [hid]; simp [restrictCM, Equiv.permCongr_apply]
        exact Subtype.ext rfl
      rw [this]; exact (key _ _).1 h

theorem isRestriction_restrictMapM :
    IsRestriction M (restrictMapM M S hS o ho hout) (restrictEmb S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    simp [restrictMapM, restrictCM, restrictEmb_apply]
  · intro d
    have hx : restrictEmb S d ∈ S := ((restrictNum S).symm d).2
    obtain ⟨h0, h1, h2⟩ := retTime_spec M.rot S hx
    refine ⟨retTime M.rot S (restrictEmb S d), h0, ?_, ?_⟩
    · simp [restrictMapM, restrictCM, restrictEmb_apply, retMap]
    · intro j hj hjk hmem
      exact h2 j hj hjk ((Set.ext_iff.mp (range_restrictEmb S) _).mp hmem)
  · intro d
    simp [restrictMapM, restrictEmb_apply]
  · intro d
    simp [restrictMapM, restrictEmb_apply]

/-- **Existence of restrictions of maps with missing edges.** -/
theorem exists_restriction_missing (hout : MissingOuterS M S hS o ho) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N),
      IsRestriction M M' ι ∧ Set.range ι = S ∧ ∃ o', ι o' = o ∧ M'.outer = o' :=
  ⟨restrictSize S, restrictMapM M S hS o ho hout, restrictEmb S,
    isRestriction_restrictMapM M S hS o ho hout, range_restrictEmb S,
    restrictNum S ⟨o, ho⟩, by simp, rfl⟩

end CutGlue
end BipolarBusemann

end
