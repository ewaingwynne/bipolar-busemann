module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceNCMain
public import BipolarBusemann.Internal.Section4.Lemma45Some
public import BipolarBusemann.Internal.Section4.BdDictFinal2

/-!
# Slice rigidity: the good set `SliceGood` and the reduction of `slices_determined`

* `SliceGood left X ζ`: the package of `review/plans/rigid-interface.md` §3 (existence and uniqueness of the
  q-most geodesics from the `x_k`, existence of `θ_k`, of the slices and of the sides, and the non-crossing
  clauses NC).
* `ae_sliceGood`: it holds almost surely (non-vacuity).
* `slices_determined_of_sliceRigid` (conditional helper, distinct name): `slices_determined` (uniform form) from
  the two rigidity statements on `SliceGood` alone.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- The good set of walks for the slice rigidity. -/
def SliceGood (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  (∀ k : ℤ, ∃ x p, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p ∧
      ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) ∧
    (∀ k : ℤ, (thetaX left X ζ k).isSome) ∧ (∀ k : ℤ, (sliceG left X ζ k).isSome) ∧
    (∀ k : ℤ, (qSideMap left X true ζ k).isSome ∧ (qSideMap left X false ζ k).isSome) ∧
    (∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X ζ m = some p → qGeod left X ζ j = some q → m ≤ j →
      Set.range q ⊆ SideEdgesHalf ζ (Set.range p) false) ∧
    (∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X ζ m = some p → qGeod left X ζ j = some q → j ≤ m →
      Set.range q ⊆ SideEdgesHalf ζ (Set.range p) true)

/-- **`SliceGood` holds almost surely.** -/
theorem ae_sliceGood (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood left X (shiftSeq ξ 0) := by
  filter_upwards [ae_existsUnique_xk W X left, ae_qGeod_isSome W X left, ae_thetaX_isSome W X left,
    ae_sliceG_isSome W X left, ae_qSide_isSome W X left, ae_nc W X left]
    with ξ hex hgeo hθ hG hside hnc
  refine ⟨fun k => ?_, hθ, hG, fun k => ⟨hside k true, hside k false⟩,
    fun m j p q hp hq hmj => (hnc m j p q hp hq).1 hmj,
    fun m j p q hp hq hjm => (hnc m j p q hp hq).2 hjm⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hgeo k)
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨p₀, -, hu⟩ := hex k x hx
  exact ⟨x, p, hx, hpq, fun p' hp' => (hu p' hp').trans (hu p hpq).symm⟩

/-- **Conditional helper for `slices_determined`** (distinct name): the uniform determination of the slices by
the sides, from the two rigidity statements on the good set `SliceGood`. -/
theorem slices_determined_of_sliceRigid (W : Weights) (X : XDPKind) (left : Bool)
    (hrigR : ∀ {ζ ζ' : ℕ → Step}, SliceGood left X ζ → SliceGood left X ζ' → ∀ {m m' : ℤ},
      qSideMap left X false ζ m = qSideMap left X false ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d))
    (hrigL : ∀ {ζ ζ' : ℕ → Step}, SliceGood left X ζ → SliceGood left X ζ' → ∀ {m m' : ℤ},
      qSideMap left X true ζ m = qSideMap left X true ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d)) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_rigid' W X left (SliceGood left X) (ae_sliceGood W X left)
    (fun ζ h k => h.1 k) hrigR hrigL

end BipolarBusemann.Internal.Section4

end
