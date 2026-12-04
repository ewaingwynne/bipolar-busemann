module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412RClass
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.RigidHdetSetHat
public import BipolarBusemann.Internal.Section4.BallDetReduce

/-!
# `HGReindex` (packet T6bF-2), part R6: the region of the `G`-slice

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`.

* `rightFaces_back`: the right faces of `ι ∘ q̂` in `M_{0,∞}` are images of right faces of `q̂` in `M(ẑ)` (the
  chain induction of `sideEdges_right_hat_of`, for a geodesic `q̂` from the source of the quadrant);
* `gRegion_forward`: the image of `Right(P̂) ∩ Left(Q̂)` lies in `Right(ι P̂) ∩ Left(ι Q̂)`;
* `gRegion_back`: the converse, for `P̂`, `Q̂` coalescing at `θ`.  It is the induction along a chain of right faces of
  `ι P̂`, which pulls the chain back to `M(ẑ)` (all its faces are images, `hRP`) and tracks membership in the left
  faces of `ι Q̂` (a crossing of `ι Q̂` is a left seed of `Q̂`, by `J1`); the start of the chain is a right face of an
  edge of the first segment of `P̂`, handled by the hypothesis `GBaseHat` (the quadrant analogue of
  `ae_slice_seg_faces`: such a face is a left face of `Q̂`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- The planar fact of the base of the chain: the right face of an edge of the first segment of `P̂` is a left
face of `Q̂`.  (True in `M_{0,∞}` for the slices of the q-most geodesics: `ae_slice_seg_faces`; its quadrant
version is the only planar input of `gRegion_back` which is not derived from `M_{0,∞}`.) -/
def GBaseHat (ζ : ℕ → Step) (P Q : ℕ → ℕ) (θ : ℕ × ℕ) : Prop :=
  ∀ s < θ.1, ∀ f', faceSideHalf ζ (P s) true = some f' → f' ∈ LeftFacesHalf ζ (Set.range Q)

/-- **The right faces of `ι ∘ q̂` are images of right faces of `q̂`** (`q̂` from the source, so that (P) holds). -/
theorem rightFaces_back (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ))))
    {X : XDPKind} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) {k : ℕ}
    (hn : n = eta (shiftSeq ξ 0) k) :
    ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q),
      ∃ f' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), f = hatEdgeId ξ n f' := by
  have hqa : ∀ p ∈ Set.range q, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
    rintro p ⟨i, rfl⟩; exact (hq.2.1 i).1
  have hR : ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e → ∀ F,
      faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n e) true = some F →
      ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e true = some g :=
    fun e he F h => faceSide_right_half0_to_hat hc hn he h
  have hP : ∀ e, e ∉ Set.range q → ∀ f ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e true = some f →
      ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e false = some g :=
    fun e he f hf hs => rightFace_not_left_boundary hg X hq he hf hs
  rintro f ⟨e, ⟨p, hp, rfl⟩, f₀, hf₀, hr⟩
  obtain ⟨g₀, hg₀⟩ := hR p (hqa p hp) f₀ hf₀
  have hf₀' : f₀ = hatEdgeId ξ n g₀ :=
    Option.some.inj (hf₀.symm.trans (faceSide_hat_half0_of_active hc (hqa p hp) hg₀))
  subst hf₀'
  have main : ∃ f', f = hatEdgeId ξ n f' ∧ ReflTransGen (fun a b =>
      FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) a b ∨
      FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) b a) g₀ f' := by
    induction hr with
    | refl => exact ⟨g₀, rfl, ReflTransGen.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨b', rfl, hb'⟩ := ih
      have hbmem : b' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) :=
        ⟨p, hp, g₀, hg₀, hb'⟩
      obtain ⟨eb, sb, hsb⟩ := rightFaces_side hbmem
      rcases hstep with ⟨e'', hn', h1, h2⟩ | ⟨e'', hn', h1, h2⟩
      · obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb h1
        have hn₁ : e₁ ∉ Set.range q := fun h => hn' ⟨e₁, h, rfl⟩
        obtain ⟨c', hc'⟩ := hR e₁ he₁ c h2
        have hcc : c = hatEdgeId ξ n c' :=
          Option.some.inj (h2.symm.trans (faceSide_hat_half0_of_active hc he₁ hc'))
        exact ⟨c', hcc, hb'.tail (Or.inl ⟨e₁, hn₁, hs₁, hc'⟩)⟩
      · obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb h2
        have hn₁ : e₁ ∉ Set.range q := fun h => hn' ⟨e₁, h, rfl⟩
        obtain ⟨c', hc'⟩ := hP e₁ hn₁ b' hbmem hs₁
        have hcc : c = hatEdgeId ξ n c' :=
          Option.some.inj (h1.symm.trans (faceSide_hat_half0_of_active hc he₁ hc'))
        exact ⟨c', hcc, hb'.tail (Or.inr ⟨e₁, hn₁, hc', hs₁⟩)⟩
  obtain ⟨f', rfl, hf'⟩ := main
  exact ⟨f', ⟨p, hp, g₀, hg₀, hf'⟩, rfl⟩

/-- The image of a face of `Right(P̂) ∩ Left(Q̂)` is a face of `Right(ι P̂) ∩ Left(ι Q̂)`. -/
theorem gRegion_forward (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {x y : ℕ} {P Q : ℕ → ℕ} (hP : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x P)
    (hQ : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) y Q) {f : ℕ}
    (hf : f ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) ∩
      LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q)) :
    hatEdgeId ξ n f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) ∩
      LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) :=
  ⟨rightFaces_image hc hg hP hf.1, leftFaces_image hc hg hQ hf.2⟩

/-- **The region of the `G`-slice of `M_{0,∞}` is the image of the region of the quadrant slice.** -/
theorem gRegion_back (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {P Q : ℕ → ℕ}
    (hPa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (P t))
    (hQa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (Q t)) {θ : ℕ × ℕ}
    (hθ : ∀ t, P (t + θ.1) = Q (t + θ.2))
    (hJ : RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
      LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) = ∅)
    (hRP : ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P),
      ∃ f' e0 s0, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e0 s0 = some f' ∧ f = hatEdgeId ξ n f')
    (hBase : GBaseHat (Zhat (shiftSeq ξ (n : ℤ))) P Q θ) {f : ℕ}
    (hf : f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) ∩
      LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q)) :
    ∃ f' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) ∩
      LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q), f = hatEdgeId ξ n f' := by
  obtain ⟨⟨e, he, f₀, hf₀, hr⟩, hL⟩ := hf
  obtain ⟨_, ⟨s₁, rfl⟩, rfl⟩ := he
  have hRf : ∀ g, ReflTransGen (fun a b => FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) a b ∨
      FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) b a) f₀ g →
      g ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) :=
    fun g hg' => ⟨hatEdgeId ξ n (P s₁), ⟨_, ⟨s₁, rfl⟩, rfl⟩, f₀, hf₀, hg'⟩
  -- the start of the chain
  obtain ⟨f₀', e0, s0, hs0, hff⟩ := hRP f₀ (hRf f₀ ReflTransGen.refl)
  have hf₀' : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (P s₁) true = some f₀' := by
    rw [hff] at hf₀
    obtain ⟨e₁, he₁, he₁e, hs₁⟩ := bdLeak_face_image hc hg hs0 hf₀
    rw [hatEdgeId_inj ξ n hc (hPa s₁) he₁ he₁e]
    exact hs₁
  have main : ∀ c, ReflTransGen (fun a b => FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) a b ∨
      FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) b a) f₀ c →
      ∃ c' g0 t0, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) g0 t0 = some c' ∧ c = hatEdgeId ξ n c' ∧
        ReflTransGen (fun a b => FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) a b ∨
          FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) b a) f₀' c' ∧
        (c ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) →
          c' ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q)) := by
    intro c hc'
    induction hc' with
    | refl =>
      refine ⟨f₀', e0, s0, hs0, hff, ReflTransGen.refl, fun hLc => ?_⟩
      by_cases hs : s₁ < θ.1
      · exact hBase s₁ hs f₀' hf₀'
      · exfalso
        have e1 := hθ (s₁ - θ.1)
        rw [show s₁ - θ.1 + θ.1 = s₁ by omega] at e1
        have hmem : f₀ ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) :=
          ⟨hatEdgeId ξ n (Q (s₁ - θ.1 + θ.2)), ⟨_, ⟨_, rfl⟩, rfl⟩, f₀, by rw [← e1]; exact hf₀,
            ReflTransGen.refl⟩
        have : f₀ ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
            LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) := ⟨hmem, hLc⟩
        rw [hJ] at this
        exact this
    | @tail b c hab hstep ih =>
      obtain ⟨b', g0, t0, hb0, rfl, hb', hbL⟩ := ih
      have hcR : c ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range P) := hRf c (hab.tail hstep)
      obtain ⟨c', ec, sc, hc0, hcc⟩ := hRP c hcR
      -- the step, in a common form
      have key : ∀ (e'' : ℕ) (σ : Bool), e'' ∉ hatEdgeId ξ n '' Set.range P →
          faceSideHalf (shiftSeq ξ 0) e'' σ = some (hatEdgeId ξ n b') →
          faceSideHalf (shiftSeq ξ 0) e'' (!σ) = some c →
          ∃ e₁, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e₁ ∧ e'' = hatEdgeId ξ n e₁ ∧
            e₁ ∉ Set.range P ∧ faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₁ σ = some b' ∧
            faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₁ (!σ) = some c' := by
        intro e'' σ hn h1 h2
        obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hb0 h1
        rw [hcc] at h2
        obtain ⟨e₂, he₂, he₂e, hs₂⟩ := bdLeak_face_image hc hg hc0 h2
        have := hatEdgeId_inj ξ n hc he₁ he₂ he₂e
        subst this
        exact ⟨e₁, he₁, rfl, fun h => hn ⟨e₁, h, rfl⟩, hs₁, hs₂⟩
      -- the data of the step
      have step : ∃ (e'' : ℕ) (σ : Bool), e'' ∉ hatEdgeId ξ n '' Set.range P ∧
          faceSideHalf (shiftSeq ξ 0) e'' σ = some (hatEdgeId ξ n b') ∧
          faceSideHalf (shiftSeq ξ 0) e'' (!σ) = some c := by
        rcases hstep with ⟨e'', hn, h1, h2⟩ | ⟨e'', hn, h1, h2⟩
        · exact ⟨e'', false, hn, h1, by simpa using h2⟩
        · exact ⟨e'', true, hn, h2, by simpa using h1⟩
      obtain ⟨e'', σ, hn, h1, h2⟩ := step
      obtain ⟨e₁, he₁, rfl, hn₁, hs₁, hs₂⟩ := key e'' σ hn h1 h2
      -- the pulled-back adjacency
      have hadj : ReflTransGen (fun a b => FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) a b ∨
          FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range P) b a) f₀' c' := by
        refine hb'.tail ?_
        cases σ
        · exact Or.inl ⟨e₁, hn₁, hs₁, by simpa using hs₂⟩
        · exact Or.inr ⟨e₁, hn₁, by simpa using hs₂, hs₁⟩
      refine ⟨c', ec, sc, hc0, hcc, hadj, fun hcL => ?_⟩
      by_cases hQe : hatEdgeId ξ n e₁ ∈ hatEdgeId ξ n '' Set.range Q
      · -- crossing an edge of `ι Q̂`: `c` is a left seed
        obtain ⟨_, ⟨t, rfl⟩, hqt⟩ := hQe
        have he₁Q : Q t = e₁ := hatEdgeId_inj ξ n hc (hQa t) he₁ hqt
        subst he₁Q
        cases σ
        · exfalso
          have hmem : c ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) :=
            ⟨hatEdgeId ξ n (Q t), ⟨_, ⟨t, rfl⟩, rfl⟩, c, by simpa using h2, ReflTransGen.refl⟩
          have : c ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
              LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) := ⟨hmem, hcL⟩
          rw [hJ] at this
          exact this
        · exact ⟨Q t, ⟨t, rfl⟩, c', by simpa using hs₂, ReflTransGen.refl⟩
      · have hn₁' : e₁ ∉ Set.range Q := fun h => hQe ⟨e₁, h, rfl⟩
        have hbL' : hatEdgeId ξ n b' ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) :=
          leftFaces_cross hQe (!σ) h2 (by simpa using h1) hcL
        exact leftFaces_cross hn₁' σ hs₁ hs₂ (hbL hbL')
  obtain ⟨c', g0, t0, -, hfc, hadj, hLf⟩ := main f hr
  exact ⟨c', ⟨⟨P s₁, ⟨s₁, rfl⟩, f₀', hf₀', hadj⟩, hLf hL⟩, hfc⟩

/-- `GBaseHat` is trivial for the degenerate slice with an empty first segment. -/
theorem gBaseHat_of_fst_zero (ζ : ℕ → Step) (P Q : ℕ → ℕ) {θ : ℕ × ℕ} (h : θ.1 = 0) :
    GBaseHat ζ P Q θ := fun s hs => absurd hs (by omega)

/-- **`GBaseHat` from the partition of the faces of the quadrant by `Q̂`.**  If every face of `M(ẑ)` is a left or a
right face of `Q̂` (dual connectivity of the quadrant minus `Q̂`), and in `M_{0,∞}` the right face of an edge of
`ι P̂[0, θ^-)` is a left face of `ι Q̂` (`ae_slice_seg_faces` and `leftFaces_cross`), and `ι Q̂` has no face on both
sides (`J1`), then `GBaseHat` holds. -/
theorem gBaseHat_of_partition (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {y : ℕ} {P Q : ℕ → ℕ} {θ : ℕ × ℕ} (hPa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (P t))
    (hQg : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) y Q)
    (hJ : RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
      LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) = ∅)
    (hN2 : ∀ s < θ.1, ∀ f, faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n (P s)) true = some f →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q))
    (hU : ∀ f' e s, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some f' →
      f' ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q) ∨
        f' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Q)) :
    GBaseHat (Zhat (shiftSeq ξ (n : ℤ))) P Q θ := by
  intro s hs f' hf'
  rcases hU f' (P s) true hf' with h | h
  · exact h
  · exfalso
    have h1 := hN2 s hs _ (faceSide_hat_half0_of_active hc (hPa s) hf')
    have : hatEdgeId ξ n f' ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) ∩
        LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range Q) := ⟨rightFaces_image hc hg hQg h, h1⟩
    rw [hJ] at this
    exact this

end BipolarBusemann.Internal.Section4

end
