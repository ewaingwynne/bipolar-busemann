module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRestrConn

/-!
# Slice structure (packet SS): `SliceRestrData`, conditional on clause (c) only

Clauses (a), (b), (d) of `SliceRestrData` are proved (`ae_sliceRestr_stage`, `ae_slice_restrict_connected`).
The helper below (distinct name) reduces `SliceRestrData` to the remaining clause (c): the missing darts of the
slice lie on the face of the root dart in the restriction (`MissingOuterS`), at every stage containing the slice
with stable flags.  With it, `ae_sliceG_isSome` is
`ae_sliceG_isSome_of_restrData W X left (ae_sliceRestrData_of_missingOuter W X left hmo)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.CutGlue MeasureTheory DirectedDistances.PlanarMap

/-- **Conditional helper for `ae_sliceRestrData`** (distinct name): only clause (c) is assumed. -/
theorem ae_sliceRestrData_of_missingOuter (W : Weights) (X : XDPKind) (left : Bool)
    (hmo : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      ∀ (k₀ : ℕ) (hD : ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
          LeftFacesHalf (shiftSeq ξ 0) (Set.range q)), e < (stageN (shiftSeq ξ 0) k₀).E.length)
        (hp0 : p 0 ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
          LeftFacesHalf (shiftSeq ξ 0) (Set.range q))),
        (∀ k', k₀ ≤ k' → ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
          LeftFacesHalf (shiftSeq ξ 0) (Set.range q)),
          ((stageN (shiftSeq ξ 0) k').E[e]?.map ERec.missing) =
            ((stageN (shiftSeq ξ 0) k₀).E[e]?.map ERec.missing)) →
        MissingOuterS (kmap (stageN (shiftSeq ξ 0) k₀) (good_stageN (shiftSeq ξ 0) k₀))
          (dartSet (stageN (shiftSeq ξ 0) k₀) (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q))))
          (dartSet_edgeInv (good_stageN (shiftSeq ξ 0) k₀) _)
          ⟨2 * p 0, by have := hD _ hp0; omega⟩
          (by
            show (2 * p 0) / 2 ∈ sliceDSet (shiftSeq ξ 0) p q θ _
            rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hp0)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      SliceRestrData (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) := by
  filter_upwards [hmo, ae_sliceRestr_stage W X left, ae_slice_restrict_connected W X left]
    with ξ hmo hst hconn k p q θ hp hq hθ
  obtain ⟨-, hp0, k₀, hD, hflag⟩ := hst k p q θ hp hq hθ
  exact ⟨k₀, hD, hflag, hp0, hmo k p q θ hp hq hθ k₀ hD hp0 hflag, hconn k p q θ hp hq hθ k₀ hD⟩

end BipolarBusemann.Internal.Section4

end
