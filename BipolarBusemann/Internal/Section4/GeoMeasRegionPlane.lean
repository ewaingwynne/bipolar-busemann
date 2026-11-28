module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoFinal
public import BipolarBusemann.Internal.Section4.HatPrimePlane
public import BipolarBusemann.Internal.Transport.MirrorSetsTime

/-!
# HREG-S2, part 1: the plane region `ι(M̂'_{τ₁,∞})` (S2a, S2b)

`pastRegion η m` is the set of the edge times of the path `P_η = betaRLSet η m ∪ betaRVSet η m` (the rightmost
in-path to `λ_m^-` followed by the rightmost path from `λ_m^-`) and of the edges of time `≤ 0` bordering a face on
the right of `P_η`.

* `region_eq`, `ae_region_eq` (S2a): the mirror image of `hatEdges' ξ τ₁` is `pastRegion η (tm τ₁)`.  The inclusion
  `⊆` is `hatEdges'_mirror_border` and `geo_past`; the inclusion `⊇` uses `leftFaces_gt` (a face on the left of
  `β^L_n ∪ β_n` is created after time `n`), so that the clause `n ≤ t` of `hatEdges'` is automatic.
* `future_containment`, `ae_future_containment` (S2b): the faces on the right of `P_η` are faces on the right of
  the mirrored path `pathTimesM η (tm τ₁)`; this is `leftFaces_gt` through the face map.
* `betaRVSet_eq_betaR`, `betaRLSet_eq_rightIn`: the two halves of `P_η` read from the vertex `x̄₁ = [0, true]`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Relation Internal.Section4 Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

variable {ξ η : ℤ → Step}

/-- The plane region: the path `P_η` and the past edges bordering a face on its right. -/
def pastRegion (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | t ∈ betaRLSet η m ∪ betaRVSet η m ∨ (t ≤ 0 ∧ ∃ j ∈ RightFacesPlane η (betaRLSet η m ∪ betaRVSet η m),
    faceLeftOf η t = some j ∨ faceRightOf η t = some j)}

/-- The rightmost path from `[m, false] = [0, true]` is `β̄_0^R`. -/
theorem betaRVSet_eq_betaR {m : ℤ} (hg : Glue η (m, false) (0, true)) :
    betaRVSet η m = {t | ∃ k : ℕ+, betaR η 0 k = some t} := by
  ext t
  simp only [betaRVSet, betaR, Set.mem_ofPred_eq]
  simp only [rightPathPlane_glue η _ hg]

/-- A face on the left of `β_n^L ∪ β_n` is on the left of `pathTimes ξ n`. -/
theorem leftFaces_hat_subset (hR : PlaneReg ξ) (n : ℤ) :
    LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) ⊆ LeftFacesPlane ξ (pathTimes ξ n) := by
  intro j hj
  rw [(hR.sub n).1]
  exact leftFaces_gt hR.osc hR.exh hR.acyc (hR.sub n) hj

/-- **S2b.** The faces on the right of `P_η` are on the right of the mirrored path `pathTimesM`. -/
theorem future_containment (hR : PlaneReg ξ) (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I) (n : ℤ) :
    RightFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n)) ⊆
      RightFacesPlane η (pathTimesM η (I.tm n)) := by
  rw [← F.image_hatFaces' hR.exh n, ← I.image_pathTimes, ← F.leftFaces hR.exh]
  exact Set.image_mono (leftFaces_hat_subset hR n)

/-- An edge of `ξ` bordering a face on the left of `β_n^L ∪ β_n` is on `β_n^L` or has time `≥ n`. -/
theorem border_leftFaces_ge (hR : PlaneReg ξ) (n : ℤ) {t j : ℤ}
    (hj : j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
    (hjt : faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j) : t ∈ betaLSet ξ n ∨ n ≤ t := by
  have hgt := leftFaces_gt hR.osc hR.exh hR.acyc (hR.sub n) hj
  rcases hjt with hL | hRt
  · rcases ge_of_leftFace (hR.sub n) hL (leftFaces_hat_subset hR n hj) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · have := (faceRightOf_le hRt).1
    exact Or.inr (by omega)

/-- **S2a.** The mirror image of `M̂'_{τ₁,∞}(ξ)` is the plane region `pastRegion`. -/
theorem region_eq (hRξ : PlaneReg ξ) (hRη : PlaneReg η) (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I)
    (hJ : ∀ n : ℤ, Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)))
    (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    I.tm '' hatEdges' ξ (tau1Z ξ) = pastRegion η (I.tm (tau1Z ξ)) := by
  obtain ⟨h1, -⟩ := geo_root hRξ.osc hRη.osc I hτ hτ'
  have hg : Glue η (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 (leftOutPlane_vtx h1)
  have hpast := geo_past hRξ hRη I F hJ hτ hτ'
  have hL : ∀ t, I.tm t ∈ betaRLSet η (I.tm (tau1Z ξ)) ↔ t ∈ betaLSet ξ (tau1Z ξ) := by
    intro t
    rw [← I.image_betaLSet, I.tm.injective.mem_set_image]
  have hV : ∀ t, I.tm t ∈ betaRVSet η (I.tm (tau1Z ξ)) ↔ t ∈ betaVSet ξ (tau1Z ξ) := by
    intro t
    rw [← I.image_betaVSet, I.tm.injective.mem_set_image]
  ext s
  obtain ⟨t, rfl⟩ := I.tm.surjective s
  rw [I.tm.injective.mem_set_image]
  constructor
  · intro ht
    by_cases hP : t ∈ betaLSet ξ (tau1Z ξ) ∨ t ∈ betaVSet ξ (tau1Z ξ)
    · left
      rcases hP with h | h
      · exact Or.inl ((hL t).2 h)
      · exact Or.inr ((hV t).2 h)
    · rcases hpast t ht with hle | hB
      · exact Or.inr ⟨hle, hatEdges'_mirror_border hRξ hRη I F _ ht⟩
      · left; right
        rw [betaRVSet_eq_betaR hg]
        exact hB
  · rintro (hP | ⟨-, k, hk, hkt⟩)
    · rcases hP with h | h
      · exact Or.inl ((hL t).1 h)
      · exact Or.inr (Or.inl ((hV t).1 h))
    · rw [← F.image_hatFaces' hRξ.exh] at hk
      have hsub := MirrorFaceMap.leftFaces_subset (ξ := ξ) (betaLSet ξ (tau1Z ξ) ∪ betaVSet ξ (tau1Z ξ))
      obtain ⟨j, hj, hjt⟩ := (F.edge_face_iff hRξ.exh hsub t).2 ⟨k, hk, hkt⟩
      rcases border_leftFaces_ge hRξ _ hj hjt with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, j, hj, hjt⟩)

/-- **S2a, almost surely.** -/
theorem ae_region_eq (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ))
    (_ : Nonempty (MirrorFaceMap I)),
    I.tm '' hatEdges' ξ (tau1Z ξ) = pastRegion (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∧
    I.tm '' hatMissing' ξ (tau1Z ξ) =
      betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W,
    jordan_ae W] with ξ hR hR' hτ hτ' hJ I hF
  obtain ⟨F⟩ := hF
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  refine ⟨region_eq hR hR' I F hJ h1 hτ', ?_⟩
  rw [hatMissing', Set.image_union, I.image_betaLSet, I.image_betaVSet]

/-- **S2b, almost surely.** -/
theorem ae_future_containment (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ))
    (_ : Nonempty (MirrorFaceMap I)),
    RightFacesPlane (Transport.Psi ξ)
        (betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ))) ⊆
      RightFacesPlane (Transport.Psi ξ) (pathTimesM (Transport.Psi ξ) (I.tm (tau1Z ξ))) := by
  filter_upwards [ae_planeReg W] with ξ hR I hF
  obtain ⟨F⟩ := hF
  exact future_containment hR I F _

end BipolarBusemann

end
