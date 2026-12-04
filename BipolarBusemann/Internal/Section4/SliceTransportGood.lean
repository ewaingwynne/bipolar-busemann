module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportRegion
public import BipolarBusemann.Internal.Section4.SliceRigidReduce

/-!
# Slice transport (packet TR), part 3: the good set `SliceGood3` and `hT` from the segment transport

* `SliceFramesAll`, `SliceGood3`: `SliceGood2` together with the late-stage frames of every slice
  (`ae_slice_region_colour`).
* `ae_sliceGood3`: `SliceGood3` holds almost surely.
* `sideTransport_of_segTransport`: the transport statement `hT` of `slices_determined_of_sideTransport`
  (for `SliceGood3`) from the transport of the segments and of the outer arc `B` alone, using
  `sliceDSet_transport` for the region.
* `slices_determined_of_segTransport`: conditional helper (distinct name) for `slices_determined` in the
  uniform form.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The late-stage frames of every slice, with the colour form of the region. -/
def SliceFramesAll (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ), qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q →
    coalescence? p q = some θ → ∃ x x' : ℕ, ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
      SliceLate X ζ p q θ x x' K B hc ∧
      ∀ d < 2 * (stageN ζ K).E.length,
        (hc d = 1 ↔ ∃ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
          faceIdOfDart (stageN ζ K) d = some f)

/-- `SliceGood2` with the late-stage frames of every slice. -/
def SliceGood3 (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  SliceGood2 left X ζ ∧ SliceFramesAll left X ζ

theorem sliceFramesAll_of_ae (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceFramesAll left X (shiftSeq ξ 0) := by
  filter_upwards [ae_slice_region_colour W X left] with ξ h
  exact h

/-- **`SliceGood3` holds almost surely.** -/
theorem ae_sliceGood3 (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood3 left X (shiftSeq ξ 0) := by
  filter_upwards [ae_sliceGood2 W X left, sliceFramesAll_of_ae W X left] with ξ h1 h2
  exact ⟨h1, h2⟩

/-- the reverse dart is one step further from the root -/
theorem sideReachId_inv {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : SideReachId s D X ρ j d) :
    SideReachId s D X ρ (j + 1) (d ^^^ 1) := by
  obtain ⟨N, A, K, x, hx, hxd⟩ := h
  exact ⟨N, A, K, A.edgeInv x, mem_Reach_succ_self A hx, by rw [K.edgeInv, hxd]⟩

/-- the side-index inequality `hmk` of `SliceGood2` from the index form of `hT` -/
theorem side_index_le {side : Bool} {m m' k k' : ℤ}
    (hkk : if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) :
    (if side then k ≤ m else m ≤ k - 1) ∧ (if side then k' ≤ m' else m' ≤ k' - 1) := by
  cases side
  · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
    simp only [Bool.false_eq_true, ite_false]; omega
  · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m - d ∧ k' = m' - d)
    simp only [ite_true]; omega

/-- **The transport statement `hT` from the transport of the segments and of the outer arc.**  The
hypothesis `hSeg` is the residual statement of the geodesic transport (step 4 (i) of the rigidity route,
together with the identification of the dart `2 p 0` and of the outer arc `B` of the frame): the partial
isomorphism `f` of the sides maps the segment edges `p[0, θ^-)`, `q[0, θ)` onto those of the other slice, the
outer arc onto the outer arc, and `2 p 0` onto `2 p' 0`.  The region (step (ii)) and the assembly are proved
here. -/
theorem sideTransport_of_segTransport (X : XDPKind) (left : Bool)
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
          (d / 2 ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ↔
            f d / 2 ∈ sliceDSet ζ' p' q' θ'
              (RightFacesHalf ζ' (Set.range p') ∩ LeftFacesHalf ζ' (Set.range q')))) ∧
        SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R (2 * p 0) ∧
        f (2 * p 0) = 2 * p' 0 := by
  intro ζ ζ' hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨hmk, hmk'⟩ := side_index_le hkk
  obtain ⟨r₁, hr₁⟩ := (hg.1.2 m k pm p q θ side hpm hp hq hθ hmk).2
  obtain ⟨R, hR, hev⟩ := hSeg hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq'
    hθ' hs (max r r₁)
  have hR1 : r₁ + 1 ≤ R := le_trans (by omega) hR
  refine ⟨R, le_trans (by omega) hR, ?_⟩
  obtain ⟨x1, x1', hfr⟩ := hg.2 k p q θ hp hq hθ
  obtain ⟨x2, x2', hfr'⟩ := hg'.2 k' p' q' θ' hp' hq' hθ'
  have hE := (hg.1.2 m k pm p q θ side hpm hp hq hθ hmk).1
  have hE' := (hg'.1.2 m' k' pm' p' q' θ' side hpm' hp' hq' hθ' hmk').1
  filter_upwards [hev, hfr, hr₁] with K hK hfK hrK
  obtain ⟨B, hc, L, hcol⟩ := hfK
  have hreach : SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R (2 * p 0) := by
    obtain ⟨d, hd, hde⟩ := hrK (p 0) (mem_sliceDSet_iff.2 (Or.inl (Or.inl ⟨0, L.hpos, rfl⟩)))
    rcases dart_div_eq (a := d) (b := 2 * p 0) (by rw [hde]; omega) with h | h
    · rw [← h]; exact sideReachId_mono hd (by omega)
    · have := sideReachId_inv hd
      rw [h, xor1_xor1] at this
      exact sideReachId_mono this hR1
  filter_upwards [hK, hfr'] with K' hK' hfK'
  obtain ⟨B', hc', L', hcol'⟩ := hfK'
  obtain ⟨f, hf, hseg, hbase2, hBc⟩ := hK'
  exact ⟨f, hf, sliceDSet_transport L L' hcol hcol' (regionFinal_all _ _ _ _) (regionFinal_all _ _ _ _) hE hE' hf hseg
    (hBc x1 x1' x2 x2' B B' hc hc' L L') ⟨hreach, hbase2⟩, hreach, hbase2⟩

end BipolarBusemann.Internal.Section4

end
