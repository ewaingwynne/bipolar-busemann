module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaFace
public import BipolarBusemann.Internal.Section4.BallDetBetaGlue

/-!
# `BallDet`, G3: the rotation law at frozen vertices, parts `Lfwd` and `LinA` (packet BALLDET-F, round 3)

Setting of `CompareBase` at a west time: `C = PrimeEdges ξ n`, `A = ι '' (closed left side of q in M(ẑ))`,
`S = stageN ζ₀ K` a stage in which the vertex of the dart `d` is frozen.

* `leftFaces_of_edge`: both faces of an edge off `P` that borders a left face of `P` are left faces of `P`.
* `beta_law_fwd` (**`Lfwd`**): from the forward dart of an edge of `C` that is the image of an edge of `M(ẑ)` (a
  shared edge, an edge of `β_n`), the first return of `S` to `C` is the first return to `C ∪ A`: the face on its left
  is a face of `M̂'`.
* `beta_law_inA` (**`LinA`**, off the geodesic): from a dart of `A` that is neither a forward shared dart nor a dart
  of `ι ∘ q`, the first return of `S` to `A` is the first return to `C ∪ A`: the face on its left is the image of a
  left face of `q`.

Not proved here (see the report): `LinA` at the reverse darts of `ι ∘ q` (the sector on the right of the geodesic)
and `LinC`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

/-- both faces of an edge off `P` bordering a left face of `P` are left faces of `P` -/
theorem leftFaces_of_edge {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} (he : e ∉ P) {f F : ℕ}
    (hf : f ∈ LeftFacesHalf ζ P) (hfs : faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f)
    {s : Bool} (hF : faceSideHalf ζ e s = some F) : F ∈ LeftFacesHalf ζ P := by
  cases s with
  | false =>
    rcases hfs with h | h
    · rw [h] at hF; rw [← Option.some.inj hF]; exact hf
    · exact leftFaces_cross he true h (by simpa using hF) hf
  | true =>
    rcases hfs with h | h
    · exact leftFaces_cross he false h (by simpa using hF) hf
    · rw [h] at hF; rw [← Option.some.inj hF]; exact hf

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc in
/-- **`Lfwd`.** -/
theorem beta_law_fwd (A : Set ℕ) {K k0 d : ℕ} (hK : k0 ≤ K)
    (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hdC : d / 2 ∈ PrimeEdges ξ n)
    (hhat : ∃ i, d / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) (hev : d % 2 = 0) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪ A) d y := by
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨d, hdS⟩
  have ho : d ∉ (stageN (shiftSeq ξ 0) K).outerCycle := by
    intro hout
    rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact hfzK.2 (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩)
    · exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩))
    · omega
    · omega
  obtain ⟨F, hF1, hF2⟩ := rot_face D ho
  have hdec : decide (d % 2 = 1) = false := by simp [hev]
  rw [show D.1 = d from rfl, hdec] at hF1
  have hP : PrimeFace ξ n F := by
    obtain ⟨f, hP, s, hs⟩ := hdC
    cases s with
    | false => rw [hF1] at hs; rw [Option.some.inj hs]; exact hP
    | true =>
      obtain ⟨i, hi⟩ := hhat
      rw [hi] at hs
      exact absurd hP (hat_right_not_prime hc hs)
  have hrotC : ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 / 2 ∈ PrimeEdges ξ n := ⟨F, hP, _, hF2⟩
  have hyr : y = ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 := hy.unique (stageNext_rot hS D hrotC)
  rw [hyr]
  exact stageNext_rot hS D (Or.inl hrotC)

include hc hg hq in
/-- **`LinA`, off the geodesic.** -/
theorem beta_law_inA
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {K k0 d : ℕ} (hK : k0 ≤ K) (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hdA : d / 2 ∈ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hnsh : ¬ (d / 2 ∈ PrimeEdges ξ n ∧ d % 2 = 0)) (hnP : d / 2 ∉ hatEdgeId ξ n '' Set.range q) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K)
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y := by
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨d, hdS⟩
  have hdA' := hdA
  obtain ⟨eh, heh, hde⟩ := hdA
  obtain ⟨i, rfl⟩ := sideEdges_active hg hq true eh heh
  have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∉ Set.range q := fun h => hnP ⟨_, h, hde⟩
  have hact : IsActiveEdge (shiftSeq ξ 0) (d / 2) := by
    rw [← hde, hatEdgeId_lam]; exact ⟨_, rfl⟩
  have ho : d ∉ (stageN (shiftSeq ξ 0) K).outerCycle := by
    intro hout
    rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact hfzK.2 (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩)
    · exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩))
    · have hda : d / 2 = a := by omega
      have hnone := LR_right_none ha
      have hg' : ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true =
          some g := by
        rcases mem_sideEdgesHalf_true.1 heh with h1 | ⟨f, hf, hs | hs⟩
        · exact absurd h1 hên
        · exact quad_leftFace_not_right_boundary hg X hq hên hf hs
        · exact ⟨f, hs⟩
      obtain ⟨g, hg''⟩ := hg'
      have h2 := faceSide_hat_to_half0 hc hg''
      rw [hde, hda, hnone] at h2
      exact absurd h2 (by simp)
    · have hda : d / 2 = a := by omega
      have hmiss := hS.inv.wf.ll a ha
      have hp := frozen_active_present (shiftSeq ξ 0) hK hfz hdS rfl hact
      rw [hda, hmiss] at hp
      exact absurd hp (by simp)
  obtain ⟨F, hF1, hF2⟩ := rot_face D ho
  rw [show D.1 = d from rfl] at hF1
  -- `F` is a left face of `ι ∘ q`
  have hFL : F ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
    have hmem : d / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
      rw [hside]; exact Or.inr hdA'
    rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
    · exact absurd h1 hnP
    · exact leftFaces_of_edge hnP hf hfs hF1
  have hrotA : ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 / 2 ∈
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
    rcases leftFaces_prime_or_hat hc hg hq hW hJ hFL with hP | ⟨fh, hfh, rfl⟩
    · exfalso
      cases hb : decide (d % 2 = 1) with
      | true =>
        rw [hb, ← hde] at hF1
        exact hat_right_not_prime hc hF1 hP
      | false =>
        rw [hb] at hF1
        exact hnsh ⟨⟨F, hP, false, hF1⟩, by simpa using hb⟩
    · obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
      obtain ⟨eh', -, hrot, hes⟩ := bdLeak_face_image hc hg hs0 hF2
      refine ⟨eh', mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, ?_⟩), hrot.symm⟩
      cases hb : decide ((((kmapCM (stageN (shiftSeq ξ 0) K) (good_stageN (shiftSeq ξ 0) K)).rot D).1 ^^^ 1) % 2 = 1) with
      | false => rw [hb] at hes; exact Or.inl hes
      | true => rw [hb] at hes; exact Or.inr hes
  have hyr : y = ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 := hy.unique (stageNext_rot hS D hrotA)
  rw [hyr]
  exact stageNext_rot hS D (Or.inr hrotA)

end BipolarBusemann.Internal.Section4

end
