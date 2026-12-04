module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRigidRadius

/-!
# Slice rigidity: reduction of `slices_determined` to the transport of the slice along a side isomorphism

* `SliceGood2 left X ζ`: `SliceGood` together with the two finite-certificate facts for every slice on a side of
  `P_m`: its edge set lies in the closed side (`ae_sliceDSet_subset_side`) and in a ball of the side
  (`ae_exists_sideRadius`).  `ae_sliceGood2`: it holds almost surely.
* `sideReachId_mono`.
* `slices_determined_of_sideTransport` (conditional helper, distinct name): `slices_determined` in the uniform
  form, from the single remaining statement `hT` (steps 4 (i)-(iii) of the rigidity route): for two good walks
  with equal side classes, partial isomorphisms of the sides of large radius map the slice edge set onto the
  slice edge set (within the reach) and the marked dart to the marked dart.  All the other hypotheses of
  `sliceMap_congr_of_restrPartIso` are discharged here.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- `SliceGood` with the finite certificates of the slices in the sides. -/
def SliceGood2 (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  SliceGood left X ζ ∧
    ∀ (m k : ℤ) (pm p q : ℕ → ℕ) (θ : ℕ × ℕ) (side : Bool),
      qGeod left X ζ m = some pm → qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q →
      coalescence? p q = some θ → (if side then k ≤ m else m ≤ k - 1) →
      sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ⊆
          SideEdgesHalf ζ (Set.range pm) side ∧
        ∃ r, ∀ᶠ K in atTop, ∀ e0 ∈ sliceDSet ζ p q θ
          (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)),
          ∃ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) r d ∧
            d / 2 = e0

/-- **`SliceGood2` holds almost surely.** -/
theorem ae_sliceGood2 (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood2 left X (shiftSeq ξ 0) := by
  filter_upwards [ae_sliceGood W X left, ae_sliceDSet_subset_side W X left, ae_exists_sideRadius W X left]
    with ξ hg hsub hrad
  refine ⟨hg, fun m k pm p q θ side hpm hp hq hθ hmk => ⟨?_, hrad m k pm p q θ side hpm hp hq hθ hmk⟩⟩
  cases side
  · exact (hsub m k pm p q θ hpm hp hq).1 (by simpa using hmk)
  · exact (hsub m k pm p q θ hpm hp hq).2 (by simpa using hmk)

theorem sideReachId_mono {s : KState} {D X : Set ℕ} {ρ j j' d : ℕ} (h : SideReachId s D X ρ j d)
    (hj : j ≤ j') : SideReachId s D X ρ j' d := by
  obtain ⟨N, A, K, x, hx, hxd⟩ := h
  exact ⟨N, A, K, x, Reach_mono A hj hx, hxd⟩

/-- The slice `G_k` of a good walk, unfolded. -/
theorem sliceG_unfold {left : Bool} {X : XDPKind} {ζ : ℕ → Step} (h : SliceGood left X ζ) (k : ℤ) :
    ∃ (p q : ℕ → ℕ) (θ : ℕ × ℕ), qGeod left X ζ (k - 1) = some p ∧ qGeod left X ζ k = some q ∧
      coalescence? p q = some θ ∧
      sliceG left X ζ k = sliceMap ζ p q θ
        (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (2 * p 0) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.2.2.1 k)
  unfold sliceG at hc
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨q, hq, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨θ, hθ, -⟩ := Option.bind_eq_some_iff.1 h3
  refine ⟨p, q, θ, hp, hq, hθ, ?_⟩
  unfold sliceG
  rw [hp, Option.bind_some, hq, Option.bind_some, hθ, Option.bind_some]

/-- **Conditional helper for `slices_determined`** (distinct name).  The hypothesis `hT` is the transport of the
slice along partial isomorphisms of the sides (the only statement of the rigidity route not proved): for good
walks `ζ`, `ζ'` whose closed sides of `P_m`, `P_{m'}` have the same class, and every `r`, there is `R ≥ r + 1`
such that for late stages some radius-`R` partial isomorphism `f` of the sides maps the edge set of the slice
`G_k` onto that of `G_{k'}` within the reach `R`, and the marked dart `2 p 0` to `2 p' 0`. -/
theorem slices_determined_of_sideTransport (W : Weights) (X : XDPKind) (left : Bool)
    (hT : ∀ {ζ ζ' : ℕ → Step}, SliceGood2 left X ζ → SliceGood2 left X ζ' →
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
          (d / 2 ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ↔
            f d / 2 ∈ sliceDSet ζ' p' q' θ'
              (RightFacesHalf ζ' (Set.range p') ∩ LeftFacesHalf ζ' (Set.range q')))) ∧
        SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R (2 * p 0) ∧
        f (2 * p 0) = 2 * p' 0) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  -- the rigidity statement for one side
  have rig : ∀ {ζ ζ' : ℕ → Step}, SliceGood2 left X ζ → SliceGood2 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      sliceG left X ζ k = sliceG left X ζ' k' := by
    intro ζ ζ' hg hg' side m m' k k' hkk hs
    obtain ⟨p, q, θ, hp, hq, hθ, hG⟩ := sliceG_unfold hg.1 k
    obtain ⟨p', q', θ', hp', hq', hθ', hG'⟩ := sliceG_unfold hg'.1 k'
    have hsome : (qSideMap left X side ζ m).isSome := by
      cases side
      · exact (hg.1.2.2.2.1 m).2
      · exact (hg.1.2.2.2.1 m).1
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
    obtain ⟨hE, r₁, hr₁⟩ := hg.2 m k pm p q θ side hpm hp hq hθ hmk
    obtain ⟨hE', r₂, hr₂⟩ := hg'.2 m' k' pm' p' q' θ' side hpm' hp' hq' hθ' hmk'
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
  refine slices_determined_of_rigid' W X left (SliceGood2 left X) (ae_sliceGood2 W X left)
    (fun ζ h k => h.1.1 k) ?_ ?_
  · intro ζ ζ' hg hg' m m' hs d
    exact rig hg hg' false m m' _ _ (by simp only [Bool.false_eq_true, ite_false]; exact ⟨d, rfl, rfl⟩) hs
  · intro ζ ζ' hg hg' m m' hs d
    exact rig hg hg' true m m' _ _ (by simp only [ite_true]; exact ⟨d, rfl, rfl⟩) hs

end BipolarBusemann.Internal.Section4

end
