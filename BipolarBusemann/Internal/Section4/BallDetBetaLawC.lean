module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaLawP

/-!
# `BallDet`, G3: the rotation law at the darts of `C`, away from the lower-left boundary (packet BALLDET-F, round 3)

Setting of `BallDetBetaLaw`.

`beta_law_inC_inner` (**`LinC`**, except at the reverse darts of the lower-left stubs): from a dart `d` of
`C = PrimeEdges ξ n` that is not a dart of `A` and is not the reverse dart of an edge of the lower-left list of the
stage, at a frozen vertex, the first return `y` of the stage to `C` is the first return to `C ∪ A`, and `y` is not
the root dart `ρC` of `C` (the forward dart of the image of an edge of `M(ẑ)`): the face on the left of `d` is a face
of `M̂'`, hence the rotation successor of `d` is a dart of `C` with this face on its right, which the root dart is not.

The remaining case of `LinC` (the reverse dart of a lower-left stub: the corner of the outer face of `M_{0,∞}` on
the lower-left boundary `β_n^L`) is not proved; see the report.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **`LinC`, away from the lower-left boundary.** -/
theorem beta_law_inC_inner
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {K k0 d i0 : ℕ} (hK : k0 ≤ K) (hdS : d < 2 * (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt d))
    (hdC : d / 2 ∈ PrimeEdges ξ n)
    (hdA : d / 2 ∉ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hLL : ∀ a ∈ (stageN (shiftSeq ξ 0) K).LL, d ≠ 2 * a + 1) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n) d y) :
    StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) d y ∧
      y ≠ 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) := by
  have hS := good_stageN (shiftSeq ξ 0) K
  have hfzK := p41_fz_stageN (shiftSeq ξ 0) hK hfz
  let D : Fin (2 * (stageN (shiftSeq ξ 0) K).E.length) := ⟨d, hdS⟩
  have hnP : d / 2 ∉ hatEdgeId ξ n '' Set.range q := by
    rintro ⟨p, hp, hpe⟩
    exact hdA ⟨p, mem_sideEdgesHalf_true.2 (Or.inl hp), hpe⟩
  have ho : d ∉ (stageN (shiftSeq ξ 0) K).outerCycle := by
    intro hout
    rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact hfzK.2 (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩)
    · exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl (by rw [h, vt_fwd])⟩))
    · have hda : d / 2 = a := by omega
      obtain ⟨i, hi⟩ := hat_of_LR_prime hc hW ha (hda ▸ hdC)
      apply hdA
      rw [hda, hi]
      exact ⟨_, prime_hat_edge_mem hc hg hq (hi ▸ hda ▸ hdC), rfl⟩
    · exact hLL a ha h
  obtain ⟨F, hF1, hF2⟩ := rot_face D ho
  rw [show D.1 = d from rfl] at hF1
  have hFL : F ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
    have hmem : d / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
      rw [hside]; exact Or.inl hdC
    rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
    · exact absurd h1 hnP
    · exact leftFaces_of_edge hnP hf hfs hF1
  have hP : PrimeFace ξ n F := by
    rcases leftFaces_prime_or_hat hc hg hq hW hJ hFL with hP | ⟨fh, hfh, rfl⟩
    · exact hP
    · exfalso
      obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
      obtain ⟨eh', -, hde, hes⟩ := bdLeak_face_image hc hg hs0 hF1
      apply hdA
      refine ⟨eh', mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, ?_⟩), hde.symm⟩
      cases hb : decide (d % 2 = 1) with
      | false => rw [hb] at hes; exact Or.inl hes
      | true => rw [hb] at hes; exact Or.inr hes
  have hrotC : ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 / 2 ∈ PrimeEdges ξ n := ⟨F, hP, _, hF2⟩
  have hyr : y = ((kmapCM (stageN (shiftSeq ξ 0) K) hS).rot D).1 := hy.unique (stageNext_rot hS D hrotC)
  refine ⟨by rw [hyr]; exact stageNext_rot hS D (Or.inl hrotC), fun hroot => ?_⟩
  rw [hyr] at hroot
  rw [hroot] at hF2
  have e1 : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) / 2 =
      hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) := by omega
  have e2 : decide ((2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ^^^ 1) % 2 = 1) = true := by
    rw [xor1_even]; simp
  rw [e1, e2] at hF2
  exact hat_right_not_prime hc hF2 hP

end BipolarBusemann.Internal.Section4

end
