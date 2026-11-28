module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17iCount
public import BipolarBusemann.Internal.Section4.Thm17iMain
public import BipolarBusemann.Internal.Section4.CoalMainX

/-!
# The slice lengths of S17.1 and the assembly of Theorem 1.7 (i), (ii) (packet B10a-pre, conditional)

* `ae_sliceG_lengths_of_outer` (conditional helper, distinct name from `ae_sliceG_lengths`): almost surely
  `leftLen G_k = θ_k^-` and `rightLen G_k = θ_k + [k ≥ 1]`, given (a) almost sure existence of the slices and (b) the
  description of the external face of the slice restriction (`sliceOutDarts`), which is the planar content;
* `thm_1_7_i_of_lemma47`, `thm_1_7_ii_of_lemma47`: the conclusions of `thm_1_7_i`, `thm_1_7_ii` from the statement of
  `lemma_4_7` (for the given `xdp` and a fixed `left`) and the outer-face description.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory Filter DirectedDistances.PlanarMap
  BipolarBusemann.Internal.Quadrant KState

/-- The start vertex of `qGeod` and the q-most property of the path. -/
theorem qGeod_isQMost {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {k : ℤ} {p : ℕ → ℕ}
    (h : qGeod left X ζ k = some p) : ∃ x, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p := by
  unfold qGeod at h
  obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨x, hx, (qGeodFrom_spec h2).1⟩

/-- **Conditional helper for `ae_sliceG_lengths`** (distinct name).  The hypothesis `hout` is the planar content of
S17.1: for the slice between the q-most geodesics `p`, `q` with coalescence `θ` there is a boundary-edge option `bnd`
(some for `k ≥ 1`, none for `k ≤ 0`) such that at all large stages the present darts of the external face of every
`KSubDM` model of the slice are `sliceOutDarts p q θ bnd`; `hsome` is the almost sure existence of the slices. -/
theorem ae_sliceG_lengths_of_outer (W : Weights) (X : XDPKind) (left : Bool)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome)
    (hout : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left X (shiftSeq ξ 0) k = some θ ∧
      sliceG left X (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0) := by
  filter_upwards [hsome, hout, ae_thetaX_isSome W X left] with ξ hs ho hθ k
  obtain ⟨θ, hθ'⟩ := Option.isSome_iff_exists.1 (hθ k)
  have hθ'' := hθ'
  unfold thetaX at hθ''
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 hθ''
  obtain ⟨q, hq, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hs k)
  have hc' := hc
  unfold sliceG at hc'
  rw [hp, Option.bind_some, hq, Option.bind_some, h3, Option.bind_some] at hc'
  obtain ⟨bnd, hbk, hbnd, hext⟩ := ho k p q θ hp hq h3
  obtain ⟨x, -, hpx⟩ := qGeod_isQMost hp
  obtain ⟨x', -, hqx'⟩ := qGeod_isQMost hq
  have key := sliceMap_lens_of_outer (shiftSeq ξ 0) p q θ _ (2 * p 0) bnd c
    (fun t _ => (hpx.1.2.1 t).1) (fun t _ => (hqx'.1.2.1 t).1) (fun b hb => (hbnd b hb).1)
    (fun b hb => (hbnd b hb).2.1)
    (fun s _ t _ h => isInfGeodesic_injective hpx.1 h)
    (fun s _ t _ h => isInfGeodesic_injective hqx'.1 h)
    (fun b hb => (hbnd b hb).2.2) hext hc'
  refine ⟨θ, c, hθ', hc, key.1, ?_⟩
  rw [key.2]
  congr 1
  by_cases h1 : 1 ≤ k
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hbk.2 h1)
    simp [hb, h1]
  · have : bnd = none := by
      by_contra hne
      exact h1 (hbk.1 (Option.isSome_iff_ne_none.2 hne))
    simp [this, h1]


theorem ae_increment_eq_slice_of_outer (W : Weights) (X : XDPKind) (left : Bool)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome)
    (hout : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, U k - U (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k) :=
  ae_increment_eq_slice_of_lengths W X left (ae_sliceG_lengths_of_outer W X left hsome hout)

/-- **Theorem 1.7 (i) from Lemma 4.7** (the conclusion of `thm_1_7_i`; conditional on the outer-face description).
`h47` is the statement of `lemma_4_7` for `xdp` and `left`. -/
theorem thm_1_7_i_of_lemma47 (W : Weights) (xdp : XDPKind) (left : Bool)
    (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (h47 : (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
      iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
      (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ))
    (hout : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left xdp (shiftSeq ξ 0) (k - 1) = some p → qGeod left xdp (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ :=
  thm_1_7_i_of_lemma47_lengths W xdp left X hX hB h47.2.1 (ae_sliceG_lengths_of_outer W xdp left h47.1 hout)

/-- **Theorem 1.7 (ii) from Lemma 4.7** (the conclusion of `thm_1_7_ii`; conditional on the outer-face
description). -/
theorem thm_1_7_ii_of_lemma47 (W : Weights) (xdp : XDPKind) (left : Bool)
    (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (h47 : (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
      iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
      (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ))
    (hout : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left xdp (shiftSeq ξ 0) (k - 1) = some p → qGeod left xdp (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) :=
  thm_1_7_ii_of_lemma47_lengths W xdp left X hX hB h47.2.2.1 h47.2.2.2
    (ae_sliceG_lengths_of_outer W xdp left h47.1 hout)

end BipolarBusemann.Internal.Section4

end
