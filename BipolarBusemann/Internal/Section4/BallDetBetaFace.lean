module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueShared
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeftAe
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeftOld

/-!
# `BallDet`, G3: faces and rotation at the vertices of the pieces (packet BALLDET-F, round 3)

Tools for the rotation law of the two pieces `C = PrimeEdges ξ n` (the edges of `M̂'_{n,∞}`) and
`A = ι '' (closed left side of q in M(ẑ))`:

* `stageNext_rot`: if the rotation successor of a dart is a dart of `Q`, it is the first return to `Q`.
* `rot_face`: a dart off the outer cycle and its rotation successor: the face on the left of the first is the face
  on the right of the second (as faces of `M_{0,∞}`).
* `LR_created`, `LR_right_none`: an edge of the lower-right boundary is the first edge or is created by an east
  step with empty upper-right list; it has no face on its right.
* `prime_not_hat`, `hat_right_not_prime`: a face of `M̂'` is not the image of a face of `M(ẑ)`; the right face of
  the image of an edge of `M(ẑ)` is not a face of `M̂'`.
* `prime_hat_edge_mem`: the image of an edge of `M(ẑ)` bordering a face of `M̂'` is in the closed left side of
  every geodesic `q` from the source (it is an edge of `β_n`): the shared edges of the two pieces.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem stageNext_rot {S : KState} (hS : Good S) {Q : Set ℕ} (D : Fin (2 * S.E.length))
    (h : ((kmapCM S hS).rot D).1 / 2 ∈ Q) : StageNext S Q D.1 ((kmapCM S hS).rot D).1 :=
  ⟨1, Nat.one_pos, by rw [rotIter_one, leftNb_eq_rot hS D], Fin.isLt _, h, fun j hj hj1 => by omega⟩

/-- the face on the left of a dart off the outer cycle is the face on the right of its rotation successor -/
theorem rot_face {ζ : ℕ → Step} {K : ℕ} (D : Fin (2 * (stageN ζ K).E.length))
    (ho : D.1 ∉ (stageN ζ K).outerCycle) :
    ∃ F, faceSideHalf ζ (D.1 / 2) (decide (D.1 % 2 = 1)) = some F ∧
      faceSideHalf ζ (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot D).1 / 2)
        (decide ((((kmapCM (stageN ζ K) (good_stageN ζ K)).rot D).1 ^^^ 1) % 2 = 1)) = some F := by
  obtain ⟨F, hF⟩ := faceId_of_not_outer D.2 ho
  have h2 := faceId_rot_xor D ho
  rw [hF] at h2
  have h3 := sliceFaceSide_of_stage_dart h2
  rw [xor1_div] at h3
  exact ⟨F, sliceFaceSide_of_stage_dart hF, h3⟩

variable {ζ : ℕ → Step}

/-- an edge of the lower-right boundary is the first edge or is created by an east step with empty `UR` -/
theorem LR_created : ∀ m, ∀ a ∈ (stageN ζ m).LR, a = 0 ∨ ∃ t, t < m ∧ ζ t = Step.east ∧
    (stageN ζ t).UR = [] ∧ a = (stageN ζ t).E.length ∧ lamId ζ (t + 1) = a := by
  intro m
  induction m with
  | zero =>
    intro a ha
    left
    simpa [stageN, KState.init] using ha
  | succ m ih =>
    intro a ha
    rcases LR_step_cases ζ m with h | ⟨h, hz, hUR, -⟩
    · rw [h] at ha
      rcases ih a ha with h0 | ⟨t, ht, h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨t, by omega, h1⟩
    · rw [h] at ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases ih a ha with h0 | ⟨t, ht, h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨t, by omega, h1⟩
      · have haa : a = lamId ζ (m + 1) := by simpa using ha
        have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
        have hlam : lamId ζ (m + 1) = (stageN ζ m).E.length := by
          rw [lamId_succ, hz, hstep]; exact active_stepEast_nil hUR
        exact Or.inr ⟨m, by omega, hz, hUR, by rw [haa, hlam], haa.symm⟩

/-- an edge of the lower-right boundary has no face on its right -/
theorem LR_right_none {m a : ℕ} (ha : a ∈ (stageN ζ m).LR) : faceSideHalf ζ a true = none := by
  rcases LR_created m a ha with rfl | ⟨t, -, hz, hUR, hat, -⟩
  · have := faceSide_true_zero ζ
    rwa [lamId_zero_eq] at this
  · have hstep : (stageN ζ t).step Step.east = (stageN ζ t).stepEast := rfl
    have hE : (stageN ζ (t + 1)).E.length = (stageN ζ t).E.length + 1 := by
      rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hUR).1]
      simp
    cases h : faceSideHalf ζ a true with
    | none => rfl
    | some f =>
      exfalso
      obtain ⟨t', x, y, hz', -, hmem⟩ := faceSide_origin ζ h
      simp only [ite_true] at hmem
      have h1 := (newFace_cr hz' hmem).2
      have h2 := face_edges_lt hz' (Or.inr hmem)
      rcases Nat.lt_trichotomy t' t with ht | ht | ht
      · have := stageN_E_mono ζ (show t' + 1 ≤ t by omega)
        omega
      · subst ht; rw [hz] at hz'; cases hz'
      · have := stageN_E_mono ζ (show t + 1 ≤ t' by omega)
        omega

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc in
/-- a face of `M̂'` is not the image of a face of `M(ẑ)` -/
theorem prime_not_hat {e g : ℕ} {σ : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e σ = some g) : ¬ PrimeFace ξ n (hatEdgeId ξ n g) := by
  rintro ⟨J, hJ, hgJ⟩
  obtain ⟨j, rfl, hF1⟩ := F1_of_hat_face hc h
  rw [hatEdgeId_lam] at hgJ
  have hjJ : jdict (shiftSeq ξ (n : ℤ)) j = J := by
    have := KState.lamId_inj _ hgJ
    omega
  rw [hjJ] at hF1
  exact beta_lr_disjoint hc hJ (F1_mem_rightFaces hc.hL hc.hR hF1)

include hc in
/-- the right face of the image of an edge of `M(ẑ)` is not a face of `M̂'` -/
theorem hat_right_not_prime {i f : ℕ}
    (h : faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) true = some f) :
    ¬ PrimeFace ξ n f := by
  intro hP
  rcases faceSide_right_half0_dich hc h with ho | ⟨g, hg', rfl⟩
  · exact prime_not_old hP ho
  · exact prime_not_hat hc hg' hP

include hc hg hq in
/-- **The shared edges.**  The image of an edge of `M(ẑ)` that borders a face of `M̂'` is in the closed left side
of `q`. -/
theorem prime_hat_edge_mem {i : ℕ}
    (h : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) ∈ PrimeEdges ξ n) :
    lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
  obtain ⟨f, hP, s, hs⟩ := h
  cases s with
  | true => exact absurd hP (hat_right_not_prime hc hs)
  | false =>
    rw [hatEdgeId_lam] at hs
    rcases left_face_hat_edge_dich hc hs (prime_not_old hP) with ⟨g, hg', rfl⟩ | ⟨-, hβ⟩
    · exact absurd hP (prime_not_hat hc hg')
    · obtain ⟨i', hi', hnone⟩ := beta_edge_hat hc hβ
      have hii : i' = i := canon_jdict_inj hc.hL hc.hR hi'
      subst hii
      by_cases hmem : lamId (Zhat (shiftSeq ξ (n : ℤ))) i' ∈ Set.range q
      · exact mem_sideEdgesHalf_true.2 (Or.inl hmem)
      · obtain ⟨hh, hhs, hhL⟩ := quad_ext_left_rightFace hg X hq ⟨i', rfl⟩ hmem hnone
        exact mem_sideEdgesHalf_true.2 (Or.inr ⟨hh, hhL, Or.inr hhs⟩)

end BipolarBusemann.Internal.Section4

end
