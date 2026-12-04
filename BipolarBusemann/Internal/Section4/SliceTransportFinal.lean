module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportGreedy

/-!
# Slice transport (packet TR2), part 3: `slices_determined` from the prefix core

`slices_determined_of_prefixCore` (conditional helper, distinct name): the uniform determination of the slices
by the sides, from `SegPrefixCore` alone (the transport of the geodesic prefixes and of the outer arc).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- **Conditional helper for `slices_determined`**: from the prefix core and the outer arc. -/
theorem slices_determined_of_prefixCore (W : Weights) (X : XDPKind) (left : Bool)
    (hCore : SegPrefixCore left X) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_segTransportU W X left (segTransportU_of_prefixCore hCore)

/-- A radius-`R` restricted partial isomorphism is one of every smaller radius. -/
theorem restrPartIso_mono {R R₀ : ℕ} (h : R₀ ≤ R) {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ}
    {f : ℕ → ℕ} (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) :
    RestrPartIso R₀ s s' D X D' X' ρ ρ' f := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  exact ⟨N, N', A, A', K, K', ι, hι.mono h, fun x hx =>
    hfι x (PartIso.Keep_mono A h hx)⟩

/-- **The geodesic part of the core**: the coalescence indices agree and the first darts of the two geodesics
before their coalescence correspond (the transport of the q-most geodesics from `x_{k-1}`, `x_k` through the
avoid-bead of a common cut vertex).  Open: this is the content of the side-greedy route. -/
def SegGeodCore (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        θ' = θ ∧ (∀ t < θ.1, f (2 * p t) = 2 * p' t) ∧ (∀ t < θ.2, f (2 * q t) = 2 * q' t)

/-- **The arc part of the core**: the outer arc `B` of the frame is transported (for every radius from a
threshold on, so that it combines with `SegGeodCore`).  Open. -/
def SegArcCore (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R₀, r + 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))

/-- The two parts of the core give the prefix core (take the larger radius; the geodesic part is monotone in
the radius of the isomorphism). -/
theorem segPrefixCore_of_parts {left : Bool} {X : XDPKind} (hG : SegGeodCore left X)
    (hA : SegArcCore left X) : SegPrefixCore left X := by
  intro ζ ζ' hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨R₁, hR₁, hev₁⟩ := hG hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq'
    hθ' hs r
  obtain ⟨R₀, hR₀, hev₀⟩ := hA hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq'
    hθ' hs r
  refine ⟨max R₁ R₀, le_trans hR₁ (le_max_left _ _), ?_⟩
  filter_upwards [hev₁, hev₀ _ (le_max_right _ _)] with K h1 h0
  filter_upwards [h1, h0] with K' h1' h0' f hf hf0
  exact ⟨h1' f (restrPartIso_mono (le_max_left _ _) hf) hf0, h0' f hf hf0⟩

/-- **Conditional helper for `slices_determined`** from the two open parts (geodesic transport, outer arc). -/
theorem slices_determined_of_parts (W : Weights) (X : XDPKind) (left : Bool)
    (hG : SegGeodCore left X) (hA : SegArcCore left X) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_prefixCore W X left (segPrefixCore_of_parts hG hA)

end BipolarBusemann.Internal.Section4

end
