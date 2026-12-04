module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceNCFaces

/-!
# Non-crossing of the q-most geodesics (NC), part 2: the induction

For the Lean side definition `SideEdgesHalf` (dual connectivity that never enters the external face):

* `rightFaces_subset_of_nc`, `leftFaces_subset_of_nc`: if `Q` lies in the closed right side of `P`, `P` lies in the
  closed left side of `Q`, and `Q` has no face on both sides (J1), then the right faces of `Q` are right faces
  of `P` (and the mirror statement).  A chain from a right seed of `Q` cannot cross an edge of `P` off `Q`: such
  an edge has a face on the left of `Q`.
* `nc_induction`: for a family of paths with consecutive coalescence and the faces of `ae_slice_seg_faces`, both
  non-crossing statements hold at every distance `n`, by a joint induction on `n`.
* `ae_nc`: almost surely `P_j ⊆` the closed right side of `P_m` for `m ≤ j` and the closed left side for
  `j ≤ m` (the clause NC of `review/plans/rigid-interface.md` §3); `ae_rightFaces_mono`: the right faces of
  `P_j` are right faces of `P_m` for `m ≤ j`, and the mirror statement.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

theorem mem_sideEdges_right {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} :
    e ∈ SideEdgesHalf ζ P false ↔ e ∈ P ∨ ∃ f ∈ RightFacesHalf ζ P,
      faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f := by
  simp [SideEdgesHalf]

theorem mem_sideEdges_left {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} :
    e ∈ SideEdgesHalf ζ P true ↔ e ∈ P ∨ ∃ f ∈ LeftFacesHalf ζ P,
      faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f := by
  simp [SideEdgesHalf]

theorem rightFacesHalf_closed {ζ : ℕ → Step} {P : Set ℕ} {f g : ℕ} (hf : f ∈ RightFacesHalf ζ P)
    (h : FaceAdjHalf ζ P f g ∨ FaceAdjHalf ζ P g f) : g ∈ RightFacesHalf ζ P := by
  obtain ⟨e, he, f₀, hf₀, hr⟩ := hf
  exact ⟨e, he, f₀, hf₀, hr.tail h⟩

theorem leftFacesHalf_closed {ζ : ℕ → Step} {P : Set ℕ} {f g : ℕ} (hf : f ∈ LeftFacesHalf ζ P)
    (h : FaceAdjHalf ζ P f g ∨ FaceAdjHalf ζ P g f) : g ∈ LeftFacesHalf ζ P := by
  obtain ⟨e, he, f₀, hf₀, hr⟩ := hf
  exact ⟨e, he, f₀, hf₀, hr.tail h⟩

/-- **The right faces of `Q` are right faces of `P`**, when `Q` is on the right of `P`, `P` on the left of `Q`,
and `Q` has no face on both sides. -/
theorem rightFaces_subset_of_nc {ζ : ℕ → Step} {P Q : Set ℕ} (h1 : Q ⊆ SideEdgesHalf ζ P false)
    (h2 : P ⊆ SideEdgesHalf ζ Q true)
    (hJ : RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q = ∅) :
    RightFacesHalf ζ Q ⊆ RightFacesHalf ζ P := by
  rintro f ⟨e, he, g₀, hg₀, hr⟩
  have claim1 : g₀ ∈ RightFacesHalf ζ P := by
    by_cases heP : e ∈ P
    · exact ⟨e, heP, g₀, hg₀, ReflTransGen.refl⟩
    · rcases mem_sideEdges_right.mp (h1 he) with h | ⟨f', hf', hl | hr'⟩
      · exact absurd h heP
      · exact rightFacesHalf_closed hf' (Or.inl ⟨e, heP, hl, hg₀⟩)
      · rw [Option.some.inj (hg₀.symm.trans hr')]; exact hf'
  induction hr with
  | refl => exact claim1
  | @tail b c hab hstep ih =>
    have hbQ : b ∈ RightFacesHalf ζ Q := ⟨e, he, g₀, hg₀, hab⟩
    have hcQ : c ∈ RightFacesHalf ζ Q := ⟨e, he, g₀, hg₀, hab.tail hstep⟩
    have key : ∀ e' x y, e' ∉ Q → faceSideHalf ζ e' false = some x → faceSideHalf ζ e' true = some y →
        x ∈ RightFacesHalf ζ Q → y ∈ RightFacesHalf ζ Q → e' ∉ P := by
      intro e' x y he'Q hx hy hxQ hyQ he'P
      rcases mem_sideEdges_left.mp (h2 he'P) with h | ⟨fL, hfL, hl | hr'⟩
      · exact he'Q h
      · have : fL = x := Option.some.inj (hl.symm.trans hx)
        have hmem : x ∈ RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q := ⟨hxQ, this ▸ hfL⟩
        rw [hJ] at hmem; exact hmem
      · have : fL = y := Option.some.inj (hr'.symm.trans hy)
        have hmem : y ∈ RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q := ⟨hyQ, this ▸ hfL⟩
        rw [hJ] at hmem; exact hmem
    rcases hstep with ⟨e', he', hl, hr'⟩ | ⟨e', he', hl, hr'⟩
    · exact rightFacesHalf_closed ih (Or.inl ⟨e', key e' b c he' hl hr' hbQ hcQ, hl, hr'⟩)
    · exact rightFacesHalf_closed ih (Or.inr ⟨e', key e' c b he' hl hr' hcQ hbQ, hl, hr'⟩)

/-- **The left faces of `Q` are left faces of `P`**, when `Q` is on the left of `P`, `P` on the right of `Q`,
and `Q` has no face on both sides. -/
theorem leftFaces_subset_of_nc {ζ : ℕ → Step} {P Q : Set ℕ} (h1 : Q ⊆ SideEdgesHalf ζ P true)
    (h2 : P ⊆ SideEdgesHalf ζ Q false)
    (hJ : RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q = ∅) :
    LeftFacesHalf ζ Q ⊆ LeftFacesHalf ζ P := by
  rintro f ⟨e, he, g₀, hg₀, hr⟩
  have claim1 : g₀ ∈ LeftFacesHalf ζ P := by
    by_cases heP : e ∈ P
    · exact ⟨e, heP, g₀, hg₀, ReflTransGen.refl⟩
    · rcases mem_sideEdges_left.mp (h1 he) with h | ⟨f', hf', hl | hr'⟩
      · exact absurd h heP
      · rw [Option.some.inj (hg₀.symm.trans hl)]; exact hf'
      · exact leftFacesHalf_closed hf' (Or.inr ⟨e, heP, hg₀, hr'⟩)
  induction hr with
  | refl => exact claim1
  | @tail b c hab hstep ih =>
    have hbQ : b ∈ LeftFacesHalf ζ Q := ⟨e, he, g₀, hg₀, hab⟩
    have hcQ : c ∈ LeftFacesHalf ζ Q := ⟨e, he, g₀, hg₀, hab.tail hstep⟩
    have key : ∀ e' x y, e' ∉ Q → faceSideHalf ζ e' false = some x → faceSideHalf ζ e' true = some y →
        x ∈ LeftFacesHalf ζ Q → y ∈ LeftFacesHalf ζ Q → e' ∉ P := by
      intro e' x y he'Q hx hy hxQ hyQ he'P
      rcases mem_sideEdges_right.mp (h2 he'P) with h | ⟨fR, hfR, hl | hr'⟩
      · exact he'Q h
      · have : fR = x := Option.some.inj (hl.symm.trans hx)
        have hmem : x ∈ RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q := ⟨this ▸ hfR, hxQ⟩
        rw [hJ] at hmem; exact hmem
      · have : fR = y := Option.some.inj (hr'.symm.trans hy)
        have hmem : y ∈ RightFacesHalf ζ Q ∩ LeftFacesHalf ζ Q := ⟨this ▸ hfR, hyQ⟩
        rw [hJ] at hmem; exact hmem
    rcases hstep with ⟨e', he', hl, hr'⟩ | ⟨e', he', hl, hr'⟩
    · exact leftFacesHalf_closed ih (Or.inl ⟨e', key e' b c he' hl hr' hbQ hcQ, hl, hr'⟩)
    · exact leftFacesHalf_closed ih (Or.inr ⟨e', key e' c b he' hl hr' hcQ hbQ, hl, hr'⟩)

/-- **The joint induction.** -/
theorem nc_induction {ζ : ℕ → Step} (Pf : ℤ → ℕ → ℕ) (θf : ℤ → ℕ × ℕ)
    (hθ : ∀ k t, Pf (k - 1) (t + (θf k).1) = Pf k (t + (θf k).2))
    (hN1 : ∀ k, ∀ t < (θf k).2, ∃ f, faceSideHalf ζ (Pf k t) false = some f ∧
      f ∈ RightFacesHalf ζ (Set.range (Pf (k - 1))))
    (hN2 : ∀ k, ∀ t < (θf k).1, ∃ σ f, faceSideHalf ζ (Pf (k - 1) t) σ = some f ∧
      f ∈ LeftFacesHalf ζ (Set.range (Pf k)))
    (hJ : ∀ k, RightFacesHalf ζ (Set.range (Pf k)) ∩ LeftFacesHalf ζ (Set.range (Pf k)) = ∅) :
    ∀ (n : ℕ) (m : ℤ), Set.range (Pf (m + n)) ⊆ SideEdgesHalf ζ (Set.range (Pf m)) false ∧
      Set.range (Pf m) ⊆ SideEdgesHalf ζ (Set.range (Pf (m + n))) true := by
  intro n
  induction n with
  | zero =>
    intro m
    simp only [Nat.cast_zero, add_zero]
    exact ⟨fun e he => mem_sideEdges_right.mpr (Or.inl he), fun e he => mem_sideEdges_left.mpr (Or.inl he)⟩
  | succ n ih =>
    intro m
    obtain ⟨ihR, ihL⟩ := ih m
    obtain ⟨ihR1, ihL1⟩ := ih (m + 1)
    have e1 : m + ((n + 1 : ℕ) : ℤ) = m + n + 1 := by push_cast; ring
    have e2 : m + 1 + (n : ℤ) = m + n + 1 := by ring
    have e3 : m + (n : ℤ) + 1 - 1 = m + n := by ring
    have e4 : m + 1 - 1 = m := by ring
    rw [e1]
    rw [e2] at ihR1 ihL1
    refine ⟨?_, ?_⟩
    · rintro e ⟨t, rfl⟩
      by_cases ht : t < (θf (m + n + 1)).2
      · obtain ⟨f, hf, hfR⟩ := hN1 (m + n + 1) t ht
        rw [e3] at hfR
        exact mem_sideEdges_right.mpr (Or.inr ⟨f, rightFaces_subset_of_nc ihR ihL (hJ _) hfR, Or.inl hf⟩)
      · have h := hθ (m + n + 1) (t - (θf (m + n + 1)).2)
        rw [e3, show t - (θf (m + n + 1)).2 + (θf (m + n + 1)).2 = t by omega] at h
        exact ihR ⟨_, h⟩
    · rintro e ⟨t, rfl⟩
      by_cases ht : t < (θf (m + 1)).1
      · have h := hN2 (m + 1) t
        rw [e4] at h
        obtain ⟨σ, f, hf, hfL⟩ := h ht
        refine mem_sideEdges_left.mpr (Or.inr ⟨f, leftFaces_subset_of_nc ihL1 ihR1 (hJ _) hfL, ?_⟩)
        cases σ
        · exact Or.inl hf
        · exact Or.inr hf
      · have h := hθ (m + 1) (t - (θf (m + 1)).1)
        rw [e4, show t - (θf (m + 1)).1 + (θf (m + 1)).1 = t by omega] at h
        exact ihL1 ⟨_, h.symm⟩

/-- The family of q-most geodesics with its coalescence numbers and the facts used by `nc_induction`,
almost surely. -/
theorem ae_nc_family (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∃ (Pf : ℤ → ℕ → ℕ) (θf : ℤ → ℕ × ℕ),
      (∀ k, qGeod left X (shiftSeq ξ 0) k = some (Pf k)) ∧
      (∀ k, coalescence? (Pf (k - 1)) (Pf k) = some (θf k)) ∧
      (∀ k t, Pf (k - 1) (t + (θf k).1) = Pf k (t + (θf k).2)) ∧
      (∀ k, ∀ t < (θf k).2, ∃ f, faceSideHalf (shiftSeq ξ 0) (Pf k t) false = some f ∧
        f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range (Pf (k - 1)))) ∧
      (∀ k, ∀ t < (θf k).1, ∃ σ f, faceSideHalf (shiftSeq ξ 0) (Pf (k - 1) t) σ = some f ∧
        f ∈ LeftFacesHalf (shiftSeq ξ 0) (Set.range (Pf k))) ∧
      (∀ k, RightFacesHalf (shiftSeq ξ 0) (Set.range (Pf k)) ∩
        LeftFacesHalf (shiftSeq ξ 0) (Set.range (Pf k)) = ∅) := by
  filter_upwards [ae_qGeod_isSome W X left, ae_thetaX_isSome W X left, ae_slice_seg_faces W X left,
    ae_rightFaces_inter_leftFaces_empty W X left] with ξ hgeo hθs hseg hJ
  have hP : ∀ k, ∃ p, qGeod left X (shiftSeq ξ 0) k = some p := fun k =>
    Option.isSome_iff_exists.1 (hgeo k)
  choose Pf hPf using hP
  have hθ : ∀ k, ∃ θ, coalescence? (Pf (k - 1)) (Pf k) = some θ := by
    intro k
    obtain ⟨θ, hθ'⟩ := Option.isSome_iff_exists.1 (hθs k)
    unfold thetaX at hθ'
    rw [hPf (k - 1), Option.bind_some, hPf k, Option.bind_some] at hθ'
    exact ⟨θ, hθ'⟩
  choose θf hθf using hθ
  refine ⟨Pf, θf, hPf, hθf, fun k => (coalescence_spec (hθf k)).1,
    fun k => (hseg k _ _ _ (hPf (k - 1)) (hPf k) (hθf k)).1,
    fun k => (hseg k _ _ _ (hPf (k - 1)) (hPf k) (hθf k)).2, fun k => hJ k _ (hPf k)⟩

/-- **NC.**  Almost surely, for the q-most geodesics `p = P_m`, `q = P_j`: `q` lies in the closed right side of
`p` when `m ≤ j`, and in the closed left side of `p` when `j ≤ m`. -/
theorem ae_nc (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X (shiftSeq ξ 0) m = some p →
      qGeod left X (shiftSeq ξ 0) j = some q →
      (m ≤ j → Set.range q ⊆ SideEdgesHalf (shiftSeq ξ 0) (Set.range p) false) ∧
      (j ≤ m → Set.range q ⊆ SideEdgesHalf (shiftSeq ξ 0) (Set.range p) true) := by
  filter_upwards [ae_nc_family W X left] with ξ hfam m j p q hp hq
  obtain ⟨Pf, θf, hPf, -, hθ, hN1, hN2, hJ⟩ := hfam
  have hpe : p = Pf m := Option.some.inj (hp.symm.trans (hPf m))
  have hqe : q = Pf j := Option.some.inj (hq.symm.trans (hPf j))
  subst hpe; subst hqe
  refine ⟨fun hmj => ?_, fun hjm => ?_⟩
  · have := (nc_induction Pf θf hθ hN1 hN2 hJ (j - m).toNat m).1
    rwa [show m + ((j - m).toNat : ℤ) = j by omega] at this
  · have := (nc_induction Pf θf hθ hN1 hN2 hJ (m - j).toNat j).2
    rwa [show j + ((m - j).toNat : ℤ) = m by omega] at this

/-- **Monotonicity of the sides.**  Almost surely, for `m ≤ j` the right faces of `P_j` are right faces of
`P_m`, and the left faces of `P_m` are left faces of `P_j`. -/
theorem ae_rightFaces_mono (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X (shiftSeq ξ 0) m = some p →
      qGeod left X (shiftSeq ξ 0) j = some q → m ≤ j →
      RightFacesHalf (shiftSeq ξ 0) (Set.range q) ⊆ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∧
      LeftFacesHalf (shiftSeq ξ 0) (Set.range p) ⊆ LeftFacesHalf (shiftSeq ξ 0) (Set.range q) := by
  filter_upwards [ae_nc W X left, ae_rightFaces_inter_leftFaces_empty W X left]
    with ξ hnc hJ m j p q hp hq hmj
  have h1 := (hnc m j p q hp hq).1 hmj
  have h2 := (hnc j m q p hq hp).2 hmj
  exact ⟨rightFaces_subset_of_nc h1 h2 (hJ j q hq), leftFaces_subset_of_nc h2 h1 (hJ m p hp)⟩

/-- **The slices on the right of `P_m` lie in its closed right side, the slices on its left in its closed left
side** (the edge sets; step 2 of the rigidity route). -/
theorem ae_sliceDSet_subset_side (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (m k : ℤ) (pm p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) m = some pm → qGeod left X (shiftSeq ξ 0) (k - 1) = some p →
      qGeod left X (shiftSeq ξ 0) k = some q →
      (m ≤ k - 1 → sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
        LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ⊆ SideEdgesHalf (shiftSeq ξ 0) (Set.range pm) false) ∧
      (k ≤ m → sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
        LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ⊆ SideEdgesHalf (shiftSeq ξ 0) (Set.range pm) true) := by
  filter_upwards [ae_nc W X left, ae_rightFaces_mono W X left] with ξ hnc hmono m k pm p q θ hpm hp hq
  refine ⟨fun hmk => ?_, fun hkm => ?_⟩
  · rintro e ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨f, hf, hside⟩)
    · exact (hnc m (k - 1) pm p hpm hp).1 hmk ⟨t, rfl⟩
    · exact (hnc m k pm q hpm hq).1 (by omega) ⟨t, rfl⟩
    · exact mem_sideEdges_right.mpr (Or.inr ⟨f, (hmono m (k - 1) pm p hpm hp hmk).1 hf.1, hside⟩)
  · rintro e ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨f, hf, hside⟩)
    · exact (hnc m (k - 1) pm p hpm hp).2 (by omega) ⟨t, rfl⟩
    · exact (hnc m k pm q hpm hq).2 hkm ⟨t, rfl⟩
    · exact mem_sideEdges_left.mpr (Or.inr ⟨f, (hmono k m q pm hq hpm hkm).2 hf.2, hside⟩)

end BipolarBusemann.Internal.Section4

end
