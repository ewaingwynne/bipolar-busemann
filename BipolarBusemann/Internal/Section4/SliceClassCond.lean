module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceClassKSub
public import BipolarBusemann.Internal.Section4.SliceClassPlanar
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Internal.Section4.CoalMainX

/-!
# Class existence for `sliceMap` and `sliceG`, conditional on the planarity of one restriction (packet B8b)

`sliceMap_isSome_of_planar_restriction` is a conditional helper (name distinct from the source-facing
`ae_sliceG_isSome`): if at some stage `k₀` the edge set `D` of the slice is old (`< E`), its flags are stable
afterwards, the marked dart is a dart of `D`, the missing edges of `D` lie on the external face of the
restriction (`MissingOuterS`), and the restriction `restrictCM` of the stage map to `D` is planar, then
`sliceMap` is `some`.  The remaining content of `ae_sliceG_isSome` is the verification of these hypotheses
for the slice between two coalescing q-most geodesics (finiteness of the region and connectedness of `D`,
which give planarity through the Euler characteristic of the restriction).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState DirectedDistances.PlanarMap CutGlue

/-- The edge ids of the slice: the first `θ.1` edges of `p`, the first `θ.2` edges of `q`, and the edges
bounding the faces of the region `R`. -/
def sliceDSet (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) : Set ℕ :=
  {e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e} ∪
    {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}

/-- **Conditional helper for `ae_sliceG_isSome`.**  The class of the slice exists as soon as one stage
restriction of its edge set is planar (the other hypotheses are bookkeeping about the stage `k₀`). -/
theorem sliceMap_isSome_of_planar_restriction (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ)
    (k₀ : ℕ) (hD : ∀ e ∈ sliceDSet ζ p q θ R, e < (stageN ζ k₀).E.length)
    (hflag : ∀ k, k₀ ≤ k → ∀ e ∈ sliceDSet ζ p q θ R,
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing))
    (hp0 : p 0 ∈ sliceDSet ζ p q θ R)
    (hout : MissingOuterS (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
      (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)
      ⟨2 * p 0, by have := hD _ hp0; omega⟩
      (by show (2 * p 0) / 2 ∈ sliceDSet ζ p q θ R; rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hp0))
    (hplanar : (restrictCM (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
      (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)).IsPlanar) :
    (sliceMap ζ p q θ R (2 * p 0)).isSome := by
  have hlt : 2 * p 0 < 2 * (stageN ζ k₀).E.length := by have := hD _ hp0; omega
  have hoS : 2 * p 0 < 2 * (stageN ζ k₀).E.length ∧ (2 * p 0) / 2 ∈ sliceDSet ζ p q θ R :=
    ⟨hlt, by simpa using hp0⟩
  have hM : (stageRestr (good_stageN ζ k₀) (sliceDSet ζ p q θ R) (2 * p 0) hoS hout).toCombinatorialMap.IsPlanar ∧
      (stageRestr (good_stageN ζ k₀) (sliceDSet ζ p q θ R) (2 * p 0) hoS hout).IsAcyclic :=
    ⟨hplanar, stageRestr_acyclic (good_stageN ζ k₀) _ _ hoS hout⟩
  obtain ⟨K⟩ := stageRestr_ksub (good_stageN ζ k₀) (sliceDSet ζ p q θ R) (2 * p 0) hoS hout
  rw [show sliceMap ζ p q θ R (2 * p 0) = _ from
    sliceMap_eq_some_of_ksub ζ p q θ R hM K hD hflag]
  rfl

/-- **Conditional helper for `ae_sliceG_isSome`, connected form.**  The planarity hypothesis of
`sliceMap_isSome_of_planar_restriction` follows from the connectedness of the restriction (a connected
restriction of the planar stage map is planar: `isPlanar_restrictCM`).  What remains to be proved for
`ae_sliceG_isSome` is therefore: (i) the edge set `sliceDSet` of the slice is finite (`ae_slice_region_finite`
and the finiteness of the two segments), hence old and with stable flags at some stage `k₀`; (ii) `p 0` is
an edge of it; (iii) its missing edges lie on the external face of the restriction; (iv) the restriction is
connected. -/
theorem sliceMap_isSome_of_connected_restriction (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ)
    (k₀ : ℕ) (hD : ∀ e ∈ sliceDSet ζ p q θ R, e < (stageN ζ k₀).E.length)
    (hflag : ∀ k, k₀ ≤ k → ∀ e ∈ sliceDSet ζ p q θ R,
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing))
    (hp0 : p 0 ∈ sliceDSet ζ p q θ R)
    (hout : MissingOuterS (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
      (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)
      ⟨2 * p 0, by have := hD _ hp0; omega⟩
      (by show (2 * p 0) / 2 ∈ sliceDSet ζ p q θ R; rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hp0))
    (hconn : (restrictCM (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
      (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)).IsConnected) :
    (sliceMap ζ p q θ R (2 * p 0)).isSome := by
  refine sliceMap_isSome_of_planar_restriction ζ p q θ R k₀ hD hflag hp0 hout ?_
  refine isPlanar_restrictCM _ _ _ ⟨⟨2 * p 0, by have := hD _ hp0; omega⟩, ?_⟩
    (kmap_isPlanar (good_stageN ζ k₀)) hconn
  show (2 * p 0) / 2 ∈ sliceDSet ζ p q θ R
  rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hp0

/-- The data of `sliceMap_isSome_of_connected_restriction`, as a proposition: an old, flag-stable, connected
restriction of the stage map to the edge set of the slice, with the marked edge `p 0` in it and the missing
edges on its external face.  It is the content of `ae_sliceG_isSome` beyond the generic machinery. -/
def SliceRestrData (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) : Prop :=
  ∃ k₀ : ℕ, ∃ hD : (∀ e ∈ sliceDSet ζ p q θ R, e < (stageN ζ k₀).E.length),
    (∀ k, k₀ ≤ k → ∀ e ∈ sliceDSet ζ p q θ R,
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing)) ∧
    ∃ hp0 : p 0 ∈ sliceDSet ζ p q θ R,
      ∃ hout : MissingOuterS (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
        (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)
        ⟨2 * p 0, by have := hD _ hp0; omega⟩
        (by show (2 * p 0) / 2 ∈ sliceDSet ζ p q θ R; rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hp0),
      (restrictCM (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
        (sliceDSet ζ p q θ R)) (dartSet_edgeInv (good_stageN ζ k₀) _)).IsConnected

theorem sliceMap_isSome_of_data {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {R : Set ℕ}
    (h : SliceRestrData ζ p q θ R) : (sliceMap ζ p q θ R (2 * p 0)).isSome := by
  obtain ⟨k₀, hD, hflag, hp0, hout, hconn⟩ := h
  exact sliceMap_isSome_of_connected_restriction ζ p q θ R k₀ hD hflag hp0 hout hconn

open MeasureTheory in
/-- **Conditional form of `ae_sliceG_isSome`** (distinct name): if almost surely the slices between the q-most
geodesics carry the restriction data `SliceRestrData`, their classes exist. -/
theorem ae_sliceG_isSome_of_restrData (W : Weights) (X : XDPKind) (left : Bool)
    (hdata : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      SliceRestrData (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q))) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome := by
  filter_upwards [hdata, ae_thetaX_isSome W X left] with ξ hd hθ k
  obtain ⟨θ, hθ'⟩ := Option.isSome_iff_exists.1 (hθ k)
  unfold thetaX at hθ'
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 hθ'
  obtain ⟨q, hq, h3⟩ := Option.bind_eq_some_iff.1 h2
  have hs := sliceMap_isSome_of_data (hd k p q θ hp hq h3)
  unfold sliceG
  rw [hp, Option.bind_some, hq, Option.bind_some, h3, Option.bind_some]
  exact hs

end BipolarBusemann.Internal.Section4

end
