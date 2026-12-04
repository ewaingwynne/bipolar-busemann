module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArc

/-!
# Rigidity core (packet RIGID-CORE), round 2: the chain to `slices_determined`, relative to a good set

* `SegGeodCoreOn Good left X`: the statement `SegGeodCore left X` with `SliceGood3 left X` replaced by `Good`
  (`segGeodCore_iff`).
* `sliceG_eq_of_coresOn`: for a good set `Good ⊆ SliceGood3` on which the two cores hold, two good walks with
  the same side class have the same slices on that side (the chain `segPrefixCore_of_parts`,
  `segTransportU_of_prefixCore`, `segTransport_of_univ`, `sideTransport_of_segTransport`,
  `slices_determined_of_sideTransport`, redone for one pair of good walks).
* `slices_determined_of_coresOn` (conditional helper, distinct name): the uniform determination of the slices by
  the sides from the two cores on an almost sure good set.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- `SegGeodCore` relative to a good set. -/
def SegGeodCoreOn (Good : (ℕ → Step) → Prop) (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' →
      coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
          f (2 * pm 0) = 2 * pm' 0 →
        θ' = θ ∧ (∀ t < θ.1, f (2 * p t) = 2 * p' t) ∧ (∀ t < θ.2, f (2 * q t) = 2 * q' t)

theorem segGeodCore_iff (left : Bool) (X : XDPKind) :
    SegGeodCore left X ↔ SegGeodCoreOn (SliceGood3 left X) left X := Iff.rfl

/-- **Rigidity for one pair of good walks**, from the two cores on a good set. -/
theorem sliceG_eq_of_coresOn {left : Bool} {X : XDPKind} {Good : (ℕ → Step) → Prop}
    (hsub : ∀ ζ, Good ζ → SliceGood3 left X ζ) (hG : SegGeodCoreOn Good left X)
    (hA : SegArcCoreOn Good left X) {ζ ζ' : ℕ → Step} (hgG : Good ζ) (hgG' : Good ζ')
    (side : Bool) (m m' k k' : ℤ)
    (hkk : if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d
      else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
    (hs : qSideMap left X side ζ m = qSideMap left X side ζ' m') :
    sliceG left X ζ k = sliceG left X ζ' k' := by
  have hg := hsub ζ hgG
  have hg' := hsub ζ' hgG'
  obtain ⟨p, q, θ, hp, hq, hθ, hGk⟩ := sliceG_unfold hg.1.1 k
  obtain ⟨p', q', θ', hp', hq', hθ', hGk'⟩ := sliceG_unfold hg'.1.1 k'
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
  obtain ⟨hmk, hmk'⟩ := side_index_le hkk
  obtain ⟨hE, r₁, hr₁⟩ := hg.1.2 m k pm p q θ side hpm hp hq hθ hmk
  obtain ⟨hE', r₂, hr₂⟩ := hg'.1.2 m' k' pm' p' q' θ' side hpm' hp' hq' hθ' hmk'
  -- the two cores at the radius `max r₁ r₂`
  obtain ⟨R₁, hR₁, hev₁⟩ := hG hgG hgG' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ
    hp' hq' hθ' hs (max r₁ r₂)
  obtain ⟨R₀, hR₀, hev₀⟩ := hA hgG hgG' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ
    hp' hq' hθ' hs (max r₁ r₂)
  set R := max R₁ R₀ with hRdef
  have hR : max r₁ r₂ + 1 ≤ R := le_trans hR₁ (le_max_left _ _)
  have hR1 : r₁ + 1 ≤ R := le_trans (by omega) hR
  obtain ⟨x1, x1', hfr⟩ := hg.2 k p q θ hp hq hθ
  obtain ⟨x2, x2', hfr'⟩ := hg'.2 k' p' q' θ' hp' hq' hθ'
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  have e1 : qSideMap left X side ζ m = ballOfSub ζ (SideEdgesHalf ζ (Set.range pm) side) ∅ (pm 0) := by
    simp [qSideMap, hpm]
  have e2 : qSideMap left X side ζ' m' =
      ballOfSub ζ' (SideEdgesHalf ζ' (Set.range pm') side) ∅ (pm' 0) := by
    simp [qSideMap, hpm']
  have h1 : ballOfSub ζ (SideEdgesHalf ζ (Set.range pm) side) ∅ (pm 0) = some c := by
    rw [← e1]; exact hc
  have h2 : ballOfSub ζ' (SideEdgesHalf ζ' (Set.range pm') side) ∅ (pm' 0) = some c := by
    rw [← e2, ← hs]; exact hc
  rw [hGk, hGk']
  refine sliceMap_congr_of_restrPartIso (r := max r₁ r₂) (R := R) (e := pm 0) (e' := pm' 0) hR hE hE'
    ?_ ?_ ?_
  · filter_upwards [hr₁] with K hK e0 he0
    obtain ⟨d, hd, hde⟩ := hK e0 he0
    exact ⟨d, sideReachId_mono hd (le_max_left _ _), hde⟩
  · filter_upwards [hr₂] with K hK e0 he0
    obtain ⟨d, hd, hde⟩ := hK e0 he0
    exact ⟨d, sideReachId_mono hd (le_max_right _ _), hde⟩
  · filter_upwards [exists_restrPartIso_of_ballOfSub_eq h1 h2 R, hev₁, hev₀ R (le_max_right _ _), hfr,
      hr₁] with K hK hK1 hK0 hfK hrK
    obtain ⟨B, hcc, L, hcol⟩ := hfK
    have hpos : 1 ≤ θ.1 := L.hpos
    have hreach : ∀ e0 ∈ sliceDSet ζ p q θ
        (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)),
        SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R (2 * e0) := by
      intro e0 he0
      obtain ⟨d, hd, hde⟩ := hrK e0 he0
      exact sideReachId_even_of_half hd hde hR1
    filter_upwards [hK, hK1, hK0, hfr'] with K' hK' hK1' hK0' hfK'
    obtain ⟨B', hcc', L', hcol'⟩ := hfK'
    obtain ⟨f, hf, hf0⟩ := hK'
    obtain ⟨hθθ, hpf, hqf⟩ := hK1' f (restrPartIso_mono (le_max_left _ _) hf) hf0
    have harc := hK0' f hf hf0 x1 x1' x2 x2' B B' hcc hcc' L L'
    subst hθθ
    have hrp : ∀ t < θ'.1, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅
        (2 * pm 0) R (2 * p t) := fun t ht =>
      hreach _ (mem_sliceDSet_iff.2 (Or.inl (Or.inl ⟨t, ht, rfl⟩)))
    have hrq : ∀ t < θ'.2, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅
        (2 * pm 0) R (2 * q t) := fun t ht =>
      hreach _ (mem_sliceDSet_iff.2 (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
    have hseg : ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
        (segSet p q θ' (d / 2) ↔ segSet p' q' θ' (f d / 2)) := by
      intro d hd
      unfold segSet
      rw [chain_iff_of_prefix hf hrp hpf hd, chain_iff_of_prefix hf hrq hqf hd]
    have hbase : SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R
        (2 * p 0) ∧ f (2 * p 0) = 2 * p' 0 := ⟨hrp 0 hpos, hpf 0 hpos⟩
    exact ⟨f, hf, sliceDSet_transport L L' hcol hcol' (regionFinal_all _ _ _ _) (regionFinal_all _ _ _ _)
      hE hE' hf hseg harc hbase, hbase.1, hbase.2⟩

/-- **Conditional helper for `slices_determined`**: from the two cores on an almost sure good set. -/
theorem slices_determined_of_coresOn (W : Weights) (X : XDPKind) (left : Bool)
    (Good : (ℕ → Step) → Prop) (hae : ∀ᵐ ξ ∂W.lawZ, Good (shiftSeq ξ 0))
    (hsub : ∀ ζ, Good ζ → SliceGood3 left X ζ) (hG : SegGeodCoreOn Good left X)
    (hA : SegArcCoreOn Good left X) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  refine slices_determined_of_rigid' W X left Good hae (fun ζ h k => (hsub ζ h).1.1.1 k) ?_ ?_
  · intro ζ ζ' hg hg' m m' hs d
    exact sliceG_eq_of_coresOn hsub hG hA hg hg' false m m' _ _
      (by simp only [Bool.false_eq_true, ite_false]; exact ⟨d, rfl, rfl⟩) hs
  · intro ζ ζ' hg hg' m m' hs d
    exact sliceG_eq_of_coresOn hsub hG hA hg hg' true m m' _ _
      (by simp only [ite_true]; exact ⟨d, rfl, rfl⟩) hs

end BipolarBusemann.Internal.Section4

end
