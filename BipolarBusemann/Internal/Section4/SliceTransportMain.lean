module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportGood

/-!
# Slice transport (packet TR), part 4: `slices_determined` from the segment transport

`slices_determined_of_segTransport` (conditional helper, distinct name): `slices_determined` in the uniform form
from the residual transport
of the segments and of the outer arc (`hSeg`, the geodesic transport of step 4 (i) of the rigidity route);
everything else of step 4 (the region, the assembly) is proved in `SliceTransportRegion` and
`SliceTransportGood`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- **Conditional helper for `slices_determined`** (distinct name): the uniform determination of the slices by
the sides, from the transport `hSeg` of the segments and the outer
arc along the partial isomorphisms of the sides. -/
theorem slices_determined_of_segTransport (W : Weights) (X : XDPKind) (left : Bool)
    (hSeg : ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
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
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  have hT := fun {ζ ζ' : ℕ → Step} (hg : SliceGood3 left X ζ) (hg' : SliceGood3 left X ζ') =>
    sideTransport_of_segTransport X left hSeg hg hg'
  -- the rigidity statement for one side
  have rig : ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      sliceG left X ζ k = sliceG left X ζ' k' := by
    intro ζ ζ' hg hg' side m m' k k' hkk hs
    obtain ⟨p, q, θ, hp, hq, hθ, hG⟩ := sliceG_unfold hg.1.1 k
    obtain ⟨p', q', θ', hp', hq', hθ', hG'⟩ := sliceG_unfold hg'.1.1 k'
    have hsome : (qSideMap left X side ζ m).isSome := by
      cases side
      · exact (hg.1.1.2.2.2.1 m).2
      · exact (hg.1.1.2.2.2.1 m).1
    have hsome' : (qSideMap left X side ζ' m').isSome := by rw [← hs]; exact hsome
    obtain ⟨pm, hpm⟩ : ∃ pm, qGeod left X ζ m = some pm := by
      unfold qSideMap at hsome
      cases h : qGeod left X ζ m with
      | none => rw [h] at hsome; simp at hsome
      | some pm => exact ⟨pm, rfl⟩
    obtain ⟨pm', hpm'⟩ : ∃ pm', qGeod left X ζ' m' = some pm' := by
      unfold qSideMap at hsome'
      cases h : qGeod left X ζ' m' with
      | none => rw [h] at hsome'; simp at hsome'
      | some pm => exact ⟨pm, rfl⟩
    have hmk : (if side then k ≤ m else m ≤ k - 1) := by
      cases side
      · obtain ⟨d, hd, -⟩ := (by simpa using hkk : ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
        simp only [Bool.false_eq_true, ite_false]; omega
      · obtain ⟨d, hd, -⟩ := (by simpa using hkk : ∃ d : ℕ, k = m - d ∧ k' = m' - d)
        simp only [ite_true]; omega
    have hmk' : (if side then k' ≤ m' else m' ≤ k' - 1) := by
      cases side
      · obtain ⟨d, -, hd⟩ := (by simpa using hkk : ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
        simp only [Bool.false_eq_true, ite_false]; omega
      · obtain ⟨d, -, hd⟩ := (by simpa using hkk : ∃ d : ℕ, k = m - d ∧ k' = m' - d)
        simp only [ite_true]; omega
    obtain ⟨hE, r₁, hr₁⟩ := hg.1.2 m k pm p q θ side hpm hp hq hθ hmk
    obtain ⟨hE', r₂, hr₂⟩ := hg'.1.2 m' k' pm' p' q' θ' side hpm' hp' hq' hθ' hmk'
    obtain ⟨R, hR, hiso⟩ := hT hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ'
      hs (max r₁ r₂)
    rw [hG, hG']
    refine sliceMap_congr_of_restrPartIso (r := max r₁ r₂) (R := R) (e := pm 0) (e' := pm' 0) hR hE hE'
      ?_ ?_ hiso
    · filter_upwards [hr₁] with K hK e0 he0
      obtain ⟨d, hd, hde⟩ := hK e0 he0
      exact ⟨d, sideReachId_mono hd (le_max_left _ _), hde⟩
    · filter_upwards [hr₂] with K hK e0 he0
      obtain ⟨d, hd, hde⟩ := hK e0 he0
      exact ⟨d, sideReachId_mono hd (le_max_right _ _), hde⟩
  refine slices_determined_of_rigid' W X left (SliceGood3 left X) (ae_sliceGood3 W X left)
    (fun ζ h k => h.1.1.1 k) ?_ ?_
  · intro ζ ζ' hg hg' m m' hs d
    exact rig hg hg' false m m' _ _ (by simp only [Bool.false_eq_true, ite_false]; exact ⟨d, rfl, rfl⟩) hs
  · intro ζ ζ' hg hg' m m' hs d
    exact rig hg hg' true m m' _ _ (by simp only [ite_true]; exact ⟨d, rfl, rfl⟩) hs

end BipolarBusemann.Internal.Section4

end
