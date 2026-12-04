module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeft

/-!
# `BallDet` set identifications, part 12: the left side at `τ_k`, `k ≥ 0` (packet BD-S, clause 1, conditional)

Setting of `CompareBase`: `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `n = τ_k = η_k`, `k ≥ 0`.

For `k ≥ 0` the left faces of `ι ∘ q` are the old faces, the faces of `M̂'_{n,∞}` and the images of the left faces of
`q` in `M(ẑ)`.  What is proved here: the inclusions `PrimeFace ⊆ left` and `ι (left faces of q) ⊆ left`
(`prime_mem_leftFaces`, `leftFaces_image`, valid for every `n`), and the converse inclusion
`leftFaces_old_prime_hat_of`, **conditional** on the two interface facts

* `hOldNew`: a new face on the left of a left face's neighbour across an edge off `ι ∘ q`, adjacent to an old face,
  is a face of `M̂'` or the image of a left face of `q`;
* the old faces are left faces (`hOldL`), used only for the converse inclusion in
  `sideEdges_left_old_prime_hat_of`.

Both are statements about the interface of `M_{0,n}` and `M_{n,∞}` (the old upper-left list `T.UL`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

theorem prime_not_old {f : ℕ} (hf : PrimeFace ξ n f) : ¬ OldFace (shiftSeq ξ 0) n f := by
  obtain ⟨J, hJ1, rfl, -⟩ := prime_face_id hf
  rintro ⟨t, ht, x, y, hz, hF⟩
  have := KState.lamId_inj _ hF
  omega

include hc hg hq in
/-- **Left faces of `ι ∘ q`, `k ≥ 0`: the closure, conditional on the interface fact `hOldNew`.** -/
theorem leftFaces_old_prime_hat_of
    (hOldNew : ∀ (e : ℕ) (s : Bool) (b g : ℕ), e ∉ hatEdgeId ξ n '' Set.range q →
      faceSideHalf (shiftSeq ξ 0) e s = some b → faceSideHalf (shiftSeq ξ 0) e (!s) = some g →
      OldFace (shiftSeq ξ 0) n b →
      g ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      ¬ OldFace (shiftSeq ξ 0) n g →
      PrimeFace ξ n g ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), g = hatEdgeId ξ n fh)
    {f : ℕ} (hf : f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)) :
    OldFace (shiftSeq ξ 0) n f ∨ PrimeFace ξ n f ∨
      ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), f = hatEdgeId ξ n fh := by
  classical
  have cross : ∀ (e : ℕ) (s : Bool) (b' c' : ℕ), e ∉ hatEdgeId ξ n '' Set.range q →
      faceSideHalf (shiftSeq ξ 0) e s = some b' → faceSideHalf (shiftSeq ξ 0) e (!s) = some c' →
      b' ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      c' ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      (OldFace (shiftSeq ξ 0) n b' ∨ PrimeFace ξ n b' ∨
        ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), b' = hatEdgeId ξ n fh) →
      (OldFace (shiftSeq ξ 0) n c' ∨ PrimeFace ξ n c' ∨
        ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), c' = hatEdgeId ξ n fh) := by
    intro e s b' c' hn hb hc' hbL hcL hC
    by_cases hco : OldFace (shiftSeq ξ 0) n c'
    · exact Or.inl hco
    right
    rcases hC with hold | hPrime | ⟨bh, hbh, rfl⟩
    · exact hOldNew e s b' c' hn hb hc' hold hcL hco
    · -- `b'` is a face of `M̂'`
      obtain ⟨Jb, -, hbeq, hJbL⟩ := prime_face_id hPrime
      have hbo := prime_not_old hPrime
      have hact : ∃ m', e = lamId (shiftSeq ξ 0) m' := by
        cases s
        · exact active_of_faceSides _ hb (by simpa using hc')
        · exact active_of_faceSides _ (by simpa using hc') hb
      obtain ⟨m', rfl⟩ := hact
      have hnm : n ≤ m' := by
        cases s
        · exact new_right_face_edge (by simpa using hc') hco
        · exact new_right_face_edge hb hbo
      obtain ⟨j, rfl⟩ : ∃ j, m' = n + j := ⟨m' - n, by omega⟩
      obtain ⟨J1, hJ1, hs1⟩ := faceSide_half0_to_prime_of_new hb hbo
      obtain ⟨J2, hJ2, hs2⟩ := faceSide_half0_to_prime_of_new hc' hco
      have hJJ : J1 = Jb := by
        have := KState.lamId_inj _ (hJ1.symm.trans hbeq)
        omega
      subst hJJ
      by_cases hβ : lamId (shiftSeq ξ (n : ℤ)) j ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ))
      · cases s
        · obtain ⟨i', hi', hnone⟩ := beta_edge_hat hc hβ
          have hι : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') =
              lamId (shiftSeq ξ 0) (n + j) := by rw [hatEdgeId_lam, hi']
          have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i' ∉ Set.range q := fun h => hn ⟨_, h, hι⟩
          obtain ⟨hh, hhs, hhL⟩ := quad_ext_left_rightFace hg X hq ⟨i', rfl⟩ hên hnone
          have h1 := faceSide_hat_to_half0 hc hhs
          rw [hι] at h1
          right
          refine ⟨hh, hhL, ?_⟩
          have hc1 : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j)) true = some c' := by
            simpa using hc'
          exact Option.some.inj (hc1.symm.trans h1)
        · exfalso
          have hR : lamId (shiftSeq ξ (n : ℤ)) J1 ∈ RightFacesHalf (shiftSeq ξ (n : ℤ))
              (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := ⟨_, hβ, _, hs1, ReflTransGen.refl⟩
          exact beta_lr_disjoint hc hJbL hR
      · left
        refine ⟨J2, ?_, hJ2⟩
        cases s
        · exact leftFaces_cross hβ false hs1 (by simpa using hs2) hJbL
        · exact leftFaces_cross hβ true hs1 (by simpa using hs2) hJbL
    · obtain ⟨e0', s0, hs0⟩ := leftFaces_side hbh
      obtain ⟨eh, heha, rfl, hehs⟩ := bdLeak_face_image hc hg hs0 hb
      have hên : eh ∉ Set.range q := fun h => hn ⟨eh, h, rfl⟩
      obtain ⟨i, rfl⟩ := heha
      cases hs' : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) (!s) with
      | some gh =>
        have h1 := faceSide_hat_to_half0 hc hs'
        right
        refine ⟨gh, leftFaces_cross hên s hehs hs' hbh, ?_⟩
        exact Option.some.inj (hc'.symm.trans h1)
      | none =>
        cases s with
        | false =>
          exfalso
          obtain ⟨g, hg'⟩ := quad_leftFace_not_right_boundary hg X hq hên hbh hehs
          simp only [Bool.not_false] at hs'
          rw [hs'] at hg'
          exact absurd hg' (by simp)
        | true =>
          rw [hatEdgeId_lam] at hc'
          have hc'' : faceSideHalf (shiftSeq ξ 0)
              (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i)) false = some c' := by simpa using hc'
          rcases left_face_hat_edge_dich hc hc'' hco with ⟨g, hg', -⟩ | ⟨hP, -⟩
          · simp only [Bool.not_true] at hs'
            rw [hs'] at hg'
            exact absurd hg' (by simp)
          · exact Or.inl hP
  obtain ⟨e0, ⟨p, hp, rfl⟩, f0, hf0, hr⟩ := hf
  obtain ⟨i, rfl⟩ := hat_range_active hq p hp
  have hseed : OldFace (shiftSeq ξ 0) n f0 ∨ PrimeFace ξ n f0 ∨
      ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), f0 = hatEdgeId ξ n fh := by
    by_cases hold : OldFace (shiftSeq ξ 0) n f0
    · exact Or.inl hold
    right
    have hf0' := hf0
    rw [hatEdgeId_lam] at hf0'
    rcases left_face_hat_edge_dich hc hf0' hold with ⟨g, hg', rfl⟩ | ⟨hP, -⟩
    · exact Or.inr ⟨g, ⟨_, hp, g, hg', ReflTransGen.refl⟩, rfl⟩
    · exact Or.inl hP
  induction hr with
  | refl => exact hseed
  | @tail b c hab hstep ih =>
    have hbL : b ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
      ⟨_, ⟨_, hp, rfl⟩, f0, hf0, hab⟩
    have hcL : c ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
      ⟨_, ⟨_, hp, rfl⟩, f0, hf0, hab.tail hstep⟩
    rcases hstep with ⟨e, hn, h1, h2⟩ | ⟨e, hn, h1, h2⟩
    · exact cross e false b c hn h1 (by simpa using h2) hbL hcL ih
    · exact cross e true b c hn h2 (by simpa using h1) hbL hcL ih

/-- The edge ids bordering an old face. -/
def OldEdges (ξ : ℤ → Step) (n : ℕ) : Set ℕ :=
  {e | ∃ f, OldFace (shiftSeq ξ 0) n f ∧ ∃ s, faceSideHalf (shiftSeq ξ 0) e s = some f}

include hc hg hq in
/-- **(S1), conditional on the interface facts `hOldNew`, `hOldL`.**  The closed left side of `ι ∘ q` in `M_{0,∞}` at
a time `n = τ_k`, `k ≥ 0`: the edges bordering an old face, the edges bordering a face of `M̂'_{n,∞}`, and the image
of the closed left side of `q` in `M(ẑ)`. -/
theorem sideEdges_left_old_prime_hat_of
    (hOldNew : ∀ (e : ℕ) (s : Bool) (b g : ℕ), e ∉ hatEdgeId ξ n '' Set.range q →
      faceSideHalf (shiftSeq ξ 0) e s = some b → faceSideHalf (shiftSeq ξ 0) e (!s) = some g →
      OldFace (shiftSeq ξ 0) n b →
      g ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      ¬ OldFace (shiftSeq ξ 0) n g →
      PrimeFace ξ n g ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), g = hatEdgeId ξ n fh)
    (hOldL : ∀ f, OldFace (shiftSeq ξ 0) n f →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)) :
    SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      OldEdges ξ n ∪ PrimeEdges ξ n ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
  ext e
  rw [mem_sideEdgesHalf_true]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨f, hf, hs⟩)
    · exact Or.inr ⟨p, mem_sideEdgesHalf_true.2 (Or.inl hp), rfl⟩
    · rcases leftFaces_old_prime_hat_of hc hg hq hOldNew hf with hO | hP | ⟨fh, hfh, rfl⟩
      · left; left
        rcases hs with hs | hs
        · exact ⟨f, hO, false, hs⟩
        · exact ⟨f, hO, true, hs⟩
      · left; right
        rcases hs with hs | hs
        · exact ⟨f, hP, false, hs⟩
        · exact ⟨f, hP, true, hs⟩
      · right
        obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
        rcases hs with hs | hs
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, Or.inl hes⟩), rfl⟩
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, Or.inr hes⟩), rfl⟩
  · rintro ((⟨f, hO, s, hs⟩ | ⟨f, hP, s, hs⟩) | ⟨eh, heh, rfl⟩)
    · right
      refine ⟨f, hOldL f hO, ?_⟩
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · right
      refine ⟨f, prime_mem_leftFaces hc hg hq hP, ?_⟩
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rcases mem_sideEdgesHalf_true.1 heh with hp | ⟨f, hf, hs⟩
      · exact Or.inl ⟨eh, hp, rfl⟩
      · refine Or.inr ⟨hatEdgeId ξ n f, leftFaces_image hc hg hq hf, ?_⟩
        rcases hs with hs | hs
        · exact Or.inl (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)
        · exact Or.inr (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)

end BipolarBusemann.Internal.Section4

end
