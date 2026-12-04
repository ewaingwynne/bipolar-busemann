module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.RigidHdetSetStage

/-!
# `BallDet` set identifications, part 3: faces of `M_{0,∞}` on a side of `λ_{n+j}` (packet BD-S)

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `CmpCtx ξ n`.

* `OldFace ζ n f`: the face `f` of `M_{0,∞}` is created before time `n` (a face of `M_{0,n}`).
* `faceSide_right_half0_dich` (**R₋**): the face of `M_{0,∞}` on the right of the image `ι ê` of an edge of
  `M(ẑ)` is either an old face, or the image of the face of `M(ẑ)` on the right of `ê`.  (This is (R) of the
  right-side identification without the assumption `k ≥ 0`: for `k ≥ 0` the first alternative cannot occur.)
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant

/-- The face `f` of `M_{0,∞}` is created before time `n`. -/
def OldFace (ζ : ℕ → Step) (n f : ℕ) : Prop :=
  ∃ t < n, ∃ x y, ζ t = Step.face x y ∧ f = lamId ζ (t + 1)

variable {ξ : ℤ → Step} {n : ℕ}

theorem faceSide_right_half0_dich (hc : CmpCtx ξ n) {i F : ℕ}
    (h : faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) true = some F) :
    OldFace (shiftSeq ξ 0) n F ∨ ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)
      true = some g ∧ F = hatEdgeId ξ n g := by
  rw [hatEdgeId_lam] at h
  obtain ⟨t, x, y, hz, hF, hmem⟩ := faceSide_origin _ h
  by_cases ht : t < n
  · exact Or.inl ⟨t, ht, x, y, hz, hF⟩
  · right
    have ht' : n ≤ t := not_lt.mp ht
    obtain ⟨J, hJ0, hJ, hFJ⟩ := (side_dict ξ 0 (n + jdict (shiftSeq ξ (n : ℤ)) i) true).1 h
    have hJt : (J - 0).toNat = t + 1 := KState.lamId_inj _ (hFJ.symm.trans hF)
    have hprime : faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ))
        (jdict (shiftSeq ξ (n : ℤ)) i)) true = some (lamId (shiftSeq ξ (n : ℤ)) (J - n).toNat) := by
      refine (side_dict ξ (n : ℤ) (jdict (shiftSeq ξ (n : ℤ)) i) true).2 ⟨J, by omega, ?_, rfl⟩
      rw [← hJ]
      congr 1
      push_cast
      ring
    obtain ⟨g, hg⟩ := faceSide_right_prime_to_hat hc.hL hc.hR (i := i) (F := _) hprime
    refine ⟨g, hg, ?_⟩
    have h2 := faceSide_hat_to_half0 hc hg
    rw [hatEdgeId_lam] at h2
    rw [h] at h2
    exact Option.some.inj h2

end BipolarBusemann.Internal.Section4

end
