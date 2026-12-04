module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportMain

/-!
# Slice transport (packet TR), part 5: the isomorphism quantifier is universal

`segTransport_of_univ`: the existential `∃ f` of the segment transport `hSeg` of `SliceTransportMain` may be
replaced by the universal statement `∀ f` (for every `RestrPartIso f` of radius `R` with `f (2 pm 0) = 2 pm' 0`):
the isomorphism exists by `exists_restrPartIso_of_ballOfSub_eq` (equal side classes).  This is the form in which
the geodesic transport has to be proved (`slices_determined_of_segTransportU`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- **The universal form of the segment transport implies the existential one.** -/
theorem segTransport_of_univ (X : XDPKind) (left : Bool)
    (hSegU : ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        (∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
          (segSet p q θ (d / 2) ↔ segSet p' q' θ' (f d / 2))) ∧
        f (2 * p 0) = 2 * p' 0 ∧
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))) :
    ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∃ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f ∧
        (∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
          (segSet p q θ (d / 2) ↔ segSet p' q' θ' (f d / 2))) ∧
        f (2 * p 0) = 2 * p' 0 ∧
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B')) := by
  intro ζ ζ' hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨R, hR, hev⟩ := hSegU hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq'
    hθ' hs r
  refine ⟨R, hR, ?_⟩
  have hsome : (qSideMap left X side ζ m).isSome := by
    cases side
    · exact (hg.1.1.2.2.2.1 m).2
    · exact (hg.1.1.2.2.2.1 m).1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  have e1 : qSideMap left X side ζ m = ballOfSub ζ (SideEdgesHalf ζ (Set.range pm) side) ∅ (pm 0) := by
    simp [qSideMap, hpm]
  have e2 : qSideMap left X side ζ' m' = ballOfSub ζ' (SideEdgesHalf ζ' (Set.range pm') side) ∅ (pm' 0) := by
    simp [qSideMap, hpm']
  have h1 : ballOfSub ζ (SideEdgesHalf ζ (Set.range pm) side) ∅ (pm 0) = some c := by rw [← e1]; exact hc
  have h2 : ballOfSub ζ' (SideEdgesHalf ζ' (Set.range pm') side) ∅ (pm' 0) = some c := by
    rw [← e2, ← hs]; exact hc
  filter_upwards [exists_restrPartIso_of_ballOfSub_eq h1 h2 R, hev] with K hK hK2
  filter_upwards [hK, hK2] with K' hK' hK2'
  obtain ⟨f, hf, hf0⟩ := hK'
  exact ⟨f, hf, hK2' f hf hf0⟩

/-- **Conditional helper for `slices_determined`**, universal form of the segment transport. -/
theorem slices_determined_of_segTransportU (W : Weights) (X : XDPKind) (left : Bool)
    (hSegU : ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        (∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
          (segSet p q θ (d / 2) ↔ segSet p' q' θ' (f d / 2))) ∧
        f (2 * p 0) = 2 * p' 0 ∧
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_segTransport W X left (segTransport_of_univ X left hSegU)

end BipolarBusemann.Internal.Section4

end
