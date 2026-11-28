module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceFactorMain
public import BipolarBusemann.Internal.Section4.SliceMeasEvent

/-!
# C3b-factor: `slices_determined` from rigidity and finite out-degrees

* `isSome_qGeod_of_unique`: the first conjunct of `SliceGood` makes `qGeod` defined.
* `qGeodMeasAE_of_locFinOut`: a measurable version of `qGeod` from the a.s. finiteness of out-degrees of
  `M_{0,∞}` and the a.s. existence of the unique q-most geodesic.
* `slices_determined_of_rigid_locFin`: **conditional helper** (not the interface statement
  `slices_determined`).  The two rigidity statements of the interface for the walks of an a.s. set `Good`
  whose first clause is the `SliceGood` clause on the q-most geodesics, and `∀ᵐ ξ, LocFinOut (shiftSeq ξ 0)`,
  give the uniform measurable factors `ΦL d`, `ΦR d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- A unique q-most geodesic from `x_k` makes `qGeod` defined. -/
theorem isSome_qGeod_of_unique {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {k : ℤ} {x : ℕ}
    {p : ℕ → ℕ} (hx : xk ζ k = some x) (hp : IsQMostGeodesic left X ζ x p)
    (hu : ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) : (qGeod left X ζ k).isSome := by
  classical
  have hex : ∃! p, IsQMostGeodesic left X ζ x p := ⟨p, hp, hu⟩
  have : qGeodFrom left X ζ x = some hex.choose := by
    unfold qGeodFrom; simp only [hex, ↓reduceDIte]
  simp [qGeod, hx, this]

/-- **A measurable version of `qGeod`.** -/
theorem qGeodMeasAE_of_locFinOut {μ : Measure (ℤ → Step)} {X : XDPKind} (left : Bool) (k : ℤ)
    (hLF : ∀ᵐ ξ ∂μ, LocFinOut (shiftSeq ξ 0))
    (hsome : ∀ᵐ ξ ∂μ, (qGeod left X (shiftSeq ξ 0) k).isSome) : QGeodMeasAE μ X left k :=
  qGeodMeasAE_of_geodEdges left hsome (geodEdgesMeasAE_of_locFinOut X k hLF)

/-- **Conditional helper** (not the interface statement `slices_determined`): the uniform measurable factors
of the slices through the side classes.  Hypotheses: a.s. finite out-degrees (`hLF`), an a.s. set `Good` of
walks on which the q-most geodesic from every `x_k` exists and is unique (`hgoodGeod`, the first clause of
`SliceGood`), and the two rigidity statements of the interface on `Good`. -/
theorem slices_determined_of_rigid_locFin {μ : Measure (ℤ → Step)} (X : XDPKind) (left : Bool)
    (Good : (ℕ → Step) → Prop) (hLF : ∀ᵐ ξ ∂μ, LocFinOut (shiftSeq ξ 0))
    (hgood : ∀ᵐ ξ ∂μ, Good (shiftSeq ξ 0))
    (hgoodGeod : ∀ ζ, Good ζ → ∀ k : ℤ, ∃ x p, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p ∧
      ∀ p', IsQMostGeodesic left X ζ x p' → p' = p)
    (hrigR : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X false ζ m = qSideMap left X false ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d))
    (hrigL : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X true ζ m = qSideMap left X true ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d)) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂μ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  refine slices_determined_of_rigid X left Good (fun k => ?_) hgood hrigR hrigL
  refine qGeodMeasAE_of_locFinOut left k hLF ?_
  filter_upwards [hgood] with ξ hξ
  obtain ⟨x, p, hx, hp, hu⟩ := hgoodGeod _ hξ k
  exact isSome_qGeod_of_unique hx hp hu

end BipolarBusemann.Internal.Section4
