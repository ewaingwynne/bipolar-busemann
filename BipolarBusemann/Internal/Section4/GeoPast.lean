module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.Transport.MirrorSets

/-!
# GEO-D, part 3: the past statement (`geo_past`), reduction to one comparison lemma

`geo_past`: every edge of `M̂'_{τ₁,∞}(ξ)` is, under the mirror, either in the past of `η`
(`tm t ≤ 0`) or an edge of `β̄_0^R`.

The proof here is complete **modulo** the face comparison `GeoCmp` (a conditional helper, named
separately): the faces to the right of the rightmost in-path to `x̄_1` followed by the rightmost path
from `x̄_1` are faces to the right of `pathTimes η 0` (that is, faces of `η`-time `≤ 0`).

* `geo_past_of_cmp`: `GeoCmp` implies the statement of `geo_past`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

variable {ξ η : ℤ → Step}

/-- **The face comparison** (conditional helper): the faces to the right of the rightmost in-path to `λ_m^-`
followed by the rightmost path from `λ_m^-` are faces to the right of `pathTimes η 0`. -/
def GeoCmp (η : ℤ → Step) (m : ℤ) : Prop :=
  RightFacesPlane η (betaRLSet η m ∪ betaRVSet η m) ⊆ RightFacesPlane η (pathTimes η 0)

/-- Every edge of `M̂'_{n,∞}(ξ)` has, under the mirror, a face to the right of
`ι(β_n^L) ∪ ι(β_n)` on one of its sides. -/
theorem hatEdges'_mirror_border (hRξ : PlaneReg ξ) (hRη : PlaneReg η) (I : MirrorPlaneIso ξ η)
    (F : MirrorFaceMap I) (n : ℤ) {t : ℤ} (ht : t ∈ hatEdges' ξ n) :
    ∃ j ∈ RightFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n)),
      faceLeftOf η (I.tm t) = some j ∨ faceRightOf η (I.tm t) = some j := by
  have himg : I.tm '' (betaLSet ξ n ∪ betaVSet ξ n) = betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n) := by
    rw [Set.image_union, I.image_betaLSet, I.image_betaVSet]
  rcases ht with htL | htV | ⟨-, j, hj, hjt⟩
  · obtain ⟨g, hg⟩ := faceRightOf_exists hRη.exh (I.tm t)
    refine ⟨g, rightFace_seed ?_ hg, Or.inr hg⟩
    rw [← himg]; exact ⟨t, Or.inl htL, rfl⟩
  · obtain ⟨g, hg⟩ := faceRightOf_exists hRη.exh (I.tm t)
    refine ⟨g, rightFace_seed ?_ hg, Or.inr hg⟩
    rw [← himg]; exact ⟨t, Or.inr htV, rfl⟩
  · have hsub := MirrorFaceMap.leftFaces_subset (ξ := ξ) (betaLSet ξ n ∪ betaVSet ξ n)
    obtain ⟨k, hk, hkt⟩ := (F.edge_face_iff hRξ.exh hsub t).1 ⟨j, hj, hjt⟩
    refine ⟨k, ?_, hkt⟩
    rwa [← F.image_hatFaces' hRξ.exh n]

/-- **GEO-3 (past), conditional on `GeoCmp`.** -/
theorem geo_past_of_cmp (hRξ : PlaneReg ξ) (hRη : PlaneReg η) (I : MirrorPlaneIso ξ η)
    (F : MirrorFaceMap I) (n : ℤ) (hcmp : GeoCmp η (I.tm n)) :
    ∀ t ∈ hatEdges' ξ n, I.tm t ≤ 0 ∨ ∃ k : ℕ+, betaR η 0 k = some (I.tm t) := by
  intro t ht
  by_cases hB : ∃ k : ℕ+, betaR η 0 k = some (I.tm t)
  · exact Or.inr hB
  · left
    obtain ⟨j, hj, hjt⟩ := hatEdges'_mirror_border hRξ hRη I F n ht
    have key := Set.ext_iff.1 (hRη.sub 0).2.2.2.1 (I.tm t)
    simp only [Set.mem_ofPred_eq] at key
    exact key.2 (Or.inr ⟨hB, j, hcmp hj, hjt⟩)

end BipolarBusemann

end
