module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionPath
public import BipolarBusemann.Internal.Section4.GeoMeasRegionFace

/-!
# HREG-S2, part 7: the region certificate (S2f), completeness half

`stage_rightFaces_complete`: a plane face on the right of `P` is, for all sufficiently negative `a`, a recorded
face of `m_{a,0}` on the right of the stage path, provided the right faces of `P` have index `≤ 0`, the edges of
`P` are eventually on the stage path and the past edges off `P` are eventually off the stage path.  A plane chain
of faces is finite, its faces have index `≤ 0` and its crossing edges have time `≤ 0`, so that it is a chain of the
stage for `a` small (S2e).

`stage_stD_complete`, `ae_stage_region_complete`: every past edge of the plane region is eventually in `stD`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Relation Internal.Section4 Internal.LocalLimit.Ball
  Internal.LocalLimit.Exhaust

theorem stage_rightFaces_complete {η : ℤ → Step} {P : Set ℤ}
    (hcmp : ∀ j ∈ RightFacesPlane η P, j ≤ 0)
    (hP : ∀ t ∈ P, ∀ᶠ a in atBot,
      lamId (shiftSeq η a) (t - a).toNat ∈ stP (stage η a (-a).toNat))
    (hnP : ∀ t, t ∉ P → t ≤ 0 → ∀ᶠ a in atBot,
      lamId (shiftSeq η a) (t - a).toNat ∉ stP (stage η a (-a).toNat))
    {j : ℤ} (hj : j ∈ RightFacesPlane η P) : ∀ᶠ a in atBot,
      lamId (shiftSeq η a) (j - a).toNat ∈
        stRightFaces (stage η a (-a).toNat) (stP (stage η a (-a).toNat)) := by
  obtain ⟨t0, ht0, j0, hj0, hrt⟩ := hj
  have hj0R : j0 ∈ RightFacesPlane η P := rightFace_seed ht0 hj0
  have hinv : ∀ f, ReflTransGen (fun x y => FaceAdjPlane η P x y ∨ FaceAdjPlane η P y x) j0 f →
      f ∈ RightFacesPlane η P ∧ ∀ᶠ a in atBot, ∃ e ∈ stP (stage η a (-a).toNat), ∃ f0,
        faceIdOfDart (stage η a (-a).toNat) (2 * e + 1) = some f0 ∧
        ReflTransGen (fun x y => stFaceAdj (stage η a (-a).toNat) (stP (stage η a (-a).toNat)) x y ∨
          stFaceAdj (stage η a (-a).toNat) (stP (stage η a (-a).toNat)) y x) f0
          (lamId (shiftSeq η a) (f - a).toNat) := by
    intro f hf
    induction hf with
    | refl =>
      refine ⟨hj0R, ?_⟩
      filter_upwards [hP t0 ht0, stage_face_of_plane (hcmp j0 hj0R) hj0] with a h1 h2
      exact ⟨_, h1, _, by simpa using h2, ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbF, hev⟩ := ih
      have key : ∀ (x y : ℤ) (tc : ℤ), tc ∉ P → faceLeftOf η tc = some x → faceRightOf η tc = some y →
          x ≤ 0 → y ≤ 0 → ∀ᶠ a in atBot,
            stFaceAdj (stage η a (-a).toNat) (stP (stage η a (-a).toNat))
              (lamId (shiftSeq η a) (x - a).toNat) (lamId (shiftSeq η a) (y - a).toNat) := by
        intro x y tc htc hL hRt hx hy
        have htc0 : tc ≤ 0 := by have := (faceLeftOf_gt hL).1; omega
        filter_upwards [hnP tc htc htc0, stage_face_of_plane hx hL, stage_face_of_plane hy hRt,
          eventually_le_atBot tc] with a h1 h2 h3 ha
        refine ⟨lamId (shiftSeq η a) (tc - a).toNat, lamId_lt_ext _ (by omega), h1, ?_, ?_⟩
        · simpa using h2
        · simpa using h3
      rcases hbc with ⟨tc, htc, hL, hRt⟩ | ⟨tc, htc, hL, hRt⟩
      · have hcF : c ∈ RightFacesPlane η P := ((rightFaces_closed η P) tc htc b c hL hRt).1 hbF
        refine ⟨hcF, ?_⟩
        filter_upwards [hev, key b c tc htc hL hRt (hcmp b hbF) (hcmp c hcF)] with a h1 h2
        obtain ⟨e, he, f0, hf0, hr⟩ := h1
        exact ⟨e, he, f0, hf0, hr.tail (Or.inl h2)⟩
      · have hcF : c ∈ RightFacesPlane η P := ((rightFaces_closed η P) tc htc c b hL hRt).2 hbF
        refine ⟨hcF, ?_⟩
        filter_upwards [hev, key c b tc htc hL hRt (hcmp c hcF) (hcmp b hbF)] with a h1 h2
        obtain ⟨e, he, f0, hf0, hr⟩ := h1
        exact ⟨e, he, f0, hf0, hr.tail (Or.inr h2)⟩
  exact (hinv j hrt).2

/-- **S2f, completeness** for one sequence. -/
theorem stage_stD_complete {η : ℤ → Step} {P : Set ℤ}
    (hcmp : ∀ j ∈ RightFacesPlane η P, j ≤ 0)
    (hP : ∀ t ∈ P, ∀ᶠ a in atBot,
      lamId (shiftSeq η a) (t - a).toNat ∈ stP (stage η a (-a).toNat))
    (hnP : ∀ t, t ∉ P → t ≤ 0 → ∀ᶠ a in atBot,
      lamId (shiftSeq η a) (t - a).toNat ∉ stP (stage η a (-a).toNat))
    {t : ℤ} (ht : t ≤ 0)
    (hE : t ∈ P ∨ ∃ j ∈ RightFacesPlane η P, faceLeftOf η t = some j ∨ faceRightOf η t = some j) :
    ∀ᶠ a in atBot, lamId (shiftSeq η a) (t - a).toNat ∈ stD (stage η a (-a).toNat) := by
  rcases hE with h | ⟨j, hj, hjt⟩
  · filter_upwards [hP t h] with a ha using Or.inl ha
  · rcases hjt with hL | hRt
    · filter_upwards [stage_rightFaces_complete hcmp hP hnP hj, stage_face_of_plane (hcmp j hj) hL,
        eventually_le_atBot t] with a h1 h2 ha
      exact Or.inr ⟨lamId_lt_ext _ (by omega), _, h1, Or.inl (by simpa using h2)⟩
    · filter_upwards [stage_rightFaces_complete hcmp hP hnP hj, stage_face_of_plane (hcmp j hj) hRt,
        eventually_le_atBot t] with a h1 h2 ha
      exact Or.inr ⟨lamId_lt_ext _ (by omega), _, h1, Or.inr (by simpa using h2)⟩

/-- **S2f, completeness**, almost surely. -/
theorem ae_stage_region_complete (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → t ∈ I.tm '' hatEdges' ξ (tau1Z ξ) → ∀ᶠ a in atBot,
      lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∈ stD (stage (Transport.Psi ξ) a (-a).toNat) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W,
    jordan_ae W, ae_stage_path W, ae_region_eq W] with ξ hR hR' hτ hτ' hJ hpath hreg I hF t ht htE
  obtain ⟨hE, hX⟩ := hreg I hF
  have hpath' := hpath I hF
  obtain ⟨F⟩ := hF
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  obtain ⟨g1, -⟩ := geo_root hR.osc hR'.osc I h1 hτ'
  have hglue : (Quot.mk (Glue (Transport.Psi ξ)) (I.tm (tau1Z ξ), false) : Vtx (Transport.Psi ξ)) =
      Quot.mk (Glue (Transport.Psi ξ)) (0, true) := leftOutPlane_vtx g1
  have hg : Glue (Transport.Psi ξ) (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue _ _ _).1 hglue
  have hcmp : GeoCmp (Transport.Psi ξ) (I.tm (tau1Z ξ)) :=
    geoCmp_of_jordan hR'.osc hR'.exh hR'.acyc (I.tm (tau1Z ξ)) (rightIn_exists_of_mirror hR.osc I)
      (hR'.sub 0) hglue (jordan_mirror hR.exh I F (tau1Z ξ) (hJ _))
  have hcmp' : ∀ j ∈ RightFacesPlane (Transport.Psi ξ)
      (betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ))),
      j ≤ 0 := by
    intro j hj
    have := hcmp hj
    rw [(hR'.sub 0).2.1] at this
    exact this.1
  have hpos : ∀ s ∈ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)), 0 < s := by
    rintro s ⟨k, hk⟩
    rw [rightPathPlane_glue _ _ hg] at hk
    exact (hR'.sub 0).2.2.2.2.2 k s hk
  rw [hE] at htE
  rw [hX] at hpath'
  refine stage_stD_complete hcmp' ?_ ?_ ht ?_
  · intro s hs
    by_cases hs0 : s ≤ 0
    · filter_upwards [hpath' s hs0] with a ha using ha.2 hs
    · have hsV : s ∈ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) := by
        rcases hs with h | h
        · exfalso
          rw [← I.image_betaLSet] at h
          obtain ⟨s1, hs1, rfl⟩ := h
          rcases geo_past hR hR' I F hJ h1 hτ' s1 (Or.inl hs1) with h' | h'
          · exact hs0 h'
          · have hV : I.tm s1 ∈ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) := by
              rw [betaRVSet_eq_betaR hg]; exact h'
            rw [← I.image_betaVSet, I.tm.injective.mem_set_image] at hV
            obtain ⟨k, hk⟩ := hV
            obtain ⟨m, rfl⟩ := exists_succPNat k
            have h2 := betaV_ge hR.osc hR.exh hR.acyc (hR.sub (tau1Z ξ)) m s1 hk
            have h3 := betaLSet_lt (hR.sub (tau1Z ξ)) hs1
            omega
        · exact h
      rw [betaRVSet_eq_betaR hg] at hsV
      obtain ⟨p, hp⟩ := hsV
      obtain ⟨m, rfl⟩ := exists_succPNat p
      filter_upwards [stage_UR_betaR hR'.osc m] with a ha
      obtain ⟨e, he, hee⟩ := ha
      rw [hp] at hee
      obtain ⟨-, h2⟩ := lamId_of_evLim_planeEdgeTime hee
      rw [h2]
      exact Or.inr (List.mem_of_getElem? he)
  · intro s hs hs0
    filter_upwards [hpath' s hs0] with a ha
    exact fun h => hs (ha.1 h)
  · rcases htE with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

end BipolarBusemann

end
