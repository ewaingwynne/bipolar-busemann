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
public import BipolarBusemann.Frozen.Local.RFMapOn_Reach
public import BipolarBusemann.Frozen.Local.RFMapOn_Keep

/-!
# `RFMapOn.ball`: The radius-`r` stub ball of a rooted flagged map
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in
/-- The radius-`r` stub ball of a rooted flagged map (AUTO-6, `paper.txt:L927`, [BG25, Def. 3.8]): the darts
`A.Keep r`, with the same `edgeInv`, flags and root; the rotation is that of `A` on the darts at vertices within
distance `r` (this set is invariant under `rot`) and the identity on the stubs (far ends of edges). -/
def RFMapOn.ball {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) :
    RFMapOn {d // d ∈ A.Keep r} :=
  have hreach : ∀ (s : ℕ) (d : D), d ∈ A.Reach s ↔ A.rot d ∈ A.Reach s := by
    intro s
    induction s with
    | zero => intro d; simp [RFMapOn.Reach, Equiv.Perm.sameCycle_apply_right]
    | succ s ih =>
      intro d
      simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq, Equiv.Perm.sameCycle_apply_right]
      rw [ih d]
  have hinv : ∀ d, d ∈ A.Keep r → A.edgeInv d ∈ A.Keep r := by
    rintro d (h | ⟨e, he, rfl⟩)
    · exact Or.inr ⟨d, h, rfl⟩
    · rw [A.inv_invol]; exact Or.inl he
  { edgeInv := ⟨fun d => ⟨A.edgeInv d.1, hinv _ d.2⟩, fun d => ⟨A.edgeInv d.1, hinv _ d.2⟩,
      fun d => Subtype.ext (A.inv_invol _), fun d => Subtype.ext (A.inv_invol _)⟩
    inv_invol := fun d => Subtype.ext (A.inv_invol _)
    inv_ne := fun d h => A.inv_ne d.1 (congrArg Subtype.val h)
    rot := by
      classical
      exact ⟨fun d => if h : d.1 ∈ A.Reach r then ⟨A.rot d.1, Or.inl ((hreach r _).1 h)⟩ else d,
        fun d => if h : d.1 ∈ A.Reach r then ⟨A.rot.symm d.1, Or.inl ((hreach r _).2 (by simpa using h))⟩ else d,
        fun d => by
          by_cases h : d.1 ∈ A.Reach r
          · have h' : A.rot d.1 ∈ A.Reach r := (hreach r _).1 h
            simp [h, h']
          · simp [h],
        fun d => by
          by_cases h : d.1 ∈ A.Reach r
          · have h' : A.rot.symm d.1 ∈ A.Reach r := (hreach r _).2 (by simpa using h)
            simp [h, h']
          · simp [h]⟩
    missing := fun d => A.missing d.1
    tail := fun d => A.tail d.1
    missing_inv := fun d => A.missing_inv d.1
    tail_missing := fun d h => A.tail_missing d.1 h
    tail_inv := fun d h => A.tail_inv d.1 h
    root := ⟨A.root, Or.inl (by
      have : ∀ s, A.root ∈ A.Reach s := by
        intro s
        induction s with
        | zero => exact Equiv.Perm.SameCycle.refl _ _
        | succ s ih => exact Or.inl ih
      exact this r)⟩ }

end BipolarBusemann

end

end
