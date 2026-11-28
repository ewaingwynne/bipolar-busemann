module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakMain

/-!
# Lemma 4.5, the right side of `ι ∘ P̂` in `M_{0,∞}` is the image of the right side of `P̂` (packet B9A-REST, (S))

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`.

* `rightFaces_image`: the image of a right face of `q` in `M(ẑ)` is a right face of `ι ∘ q` in `M_{0,∞}`.
* `sideEdges_right_hat_of`: **conditional helper.**  The equality (S)
  `SideEdgesHalf ζ₀ (ι '' range q) false = ι '' SideEdgesHalf ẑ (range q) false`, from the two facts
  (R) an edge of `M(ẑ)` whose image has a face on its right in `M_{0,∞}` has a face on its right in `M(ẑ)`
      (the right boundary of `M̂_{n,∞}` lies on the boundary of `M_{0,∞}`; true for `n = τ_k`, `k ≥ 0`), and
  (P) an edge of `M(ẑ)` off `q` with a right face of `q` on its right has a face on its left (a right face of
      `q` does not touch the left boundary of the quadrant from the right).
  The proof is the chain induction of `bdLeak_faces_image` applied to `RightFacesHalf`, with (R) as seed.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

theorem mem_sideEdgesHalf_false {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} :
    e ∈ SideEdgesHalf ζ P false ↔ e ∈ P ∨ ∃ f ∈ RightFacesHalf ζ P,
      faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f := Iff.rfl

/-- `faceSide_hat_to_half0` for an active edge. -/
theorem faceSide_hat_half0_of_active (hc : CmpCtx ξ n) {e : ℕ}
    (he : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {σ : Bool} {F : ℕ}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e σ = some F) :
    faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n e) σ = some (hatEdgeId ξ n F) := by
  obtain ⟨i, rfl⟩ := he
  exact faceSide_hat_to_half0 hc h

/-- Every right face of a path is on a side of some edge. -/
theorem rightFaces_side {ζ : ℕ → Step} {P : Set ℕ} {f : ℕ} (hf : f ∈ RightFacesHalf ζ P) :
    ∃ e s, faceSideHalf ζ e s = some f := by
  obtain ⟨e, -, f₀, hf₀, hr⟩ := hf
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hstep⟩
  · exact ⟨e, _, hf₀⟩
  · rcases hstep with ⟨e', -, -, h2⟩ | ⟨e', -, h1, -⟩
    · exact ⟨e', _, h2⟩
    · exact ⟨e', _, h1⟩

/-- The image of a right face of `q` in `M(ẑ)` is a right face of `ι ∘ q` in `M_{0,∞}`. -/
theorem rightFaces_image (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {x : ℕ} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x q) {f : ℕ}
    (hf : f ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)) :
    hatEdgeId ξ n f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
  have hqa : ∀ p ∈ Set.range q, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
    rintro p ⟨i, rfl⟩; exact (hq.2.1 i).1
  obtain ⟨e, he, f₀, hf₀, hr⟩ := hf
  refine ⟨hatEdgeId ξ n e, ⟨e, he, rfl⟩, hatEdgeId ξ n f₀,
    faceSide_hat_half0_of_active hc (hqa e he) hf₀, ?_⟩
  have key : ∀ e' a b, e' ∉ Set.range q →
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e' false = some a →
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e' true = some b →
      FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) (hatEdgeId ξ n a) (hatEdgeId ξ n b) := by
    intro e' a b hn h1 h2
    have hact := bdLeak_quad_active hg h1
    refine ⟨hatEdgeId ξ n e', ?_, faceSide_hat_half0_of_active hc hact h1,
      faceSide_hat_half0_of_active hc hact h2⟩
    rintro ⟨p, hp, hpe⟩
    exact hn (hatEdgeId_inj ξ n hc (hqa p hp) hact hpe ▸ hp)
  induction hr with
  | refl => exact ReflTransGen.refl
  | @tail b c _ hstep ih =>
    refine ih.tail ?_
    rcases hstep with ⟨e', hn, h1, h2⟩ | ⟨e', hn, h1, h2⟩
    · exact Or.inl (key e' b c hn h1 h2)
    · exact Or.inr (key e' c b hn h1 h2)

/-- **(S), conditional on the boundary fact (R) and the planar fact (P).** -/
theorem sideEdges_right_hat_of (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ))))
    {X : XDPKind} {x : ℕ} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x q)
    (hR : ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e → ∀ F,
      faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n e) true = some F →
      ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e true = some g)
    (hP : ∀ e, e ∉ Set.range q → ∀ f ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e true = some f →
      ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e false = some g) :
    SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false := by
  have hqa : ∀ p ∈ Set.range q, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
    rintro p ⟨i, rfl⟩; exact (hq.2.1 i).1
  -- the right faces of `ι ∘ q` are images of right faces of `q`
  have back : ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q),
      ∃ f' ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), f = hatEdgeId ξ n f' := by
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
        rcases hstep with ⟨e'', hn, h1, h2⟩ | ⟨e'', hn, h1, h2⟩
        · obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb h1
          have hn₁ : e₁ ∉ Set.range q := fun h => hn ⟨e₁, h, rfl⟩
          obtain ⟨c', hc'⟩ := hR e₁ he₁ c h2
          have hcc : c = hatEdgeId ξ n c' :=
            Option.some.inj (h2.symm.trans (faceSide_hat_half0_of_active hc he₁ hc'))
          exact ⟨c', hcc, hb'.tail (Or.inl ⟨e₁, hn₁, hs₁, hc'⟩)⟩
        · obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb h2
          have hn₁ : e₁ ∉ Set.range q := fun h => hn ⟨e₁, h, rfl⟩
          obtain ⟨c', hc'⟩ := hP e₁ hn₁ b' hbmem hs₁
          have hcc : c = hatEdgeId ξ n c' :=
            Option.some.inj (h1.symm.trans (faceSide_hat_half0_of_active hc he₁ hc'))
          exact ⟨c', hcc, hb'.tail (Or.inr ⟨e₁, hn₁, hc', hs₁⟩)⟩
    obtain ⟨f', rfl, hf'⟩ := main
    exact ⟨f', ⟨p, hp, g₀, hg₀, hf'⟩, rfl⟩
  ext e'
  rw [mem_sideEdgesHalf_false]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨f, hf, hs⟩)
    · exact ⟨p, Or.inl hp, rfl⟩
    · obtain ⟨f', hf', rfl⟩ := back f hf
      obtain ⟨eb, sb, hsb⟩ := rightFaces_side hf'
      rcases hs with hs | hs
      · obtain ⟨e₁, -, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb hs
        exact ⟨e₁, mem_sideEdgesHalf_false.2 (Or.inr ⟨f', hf', Or.inl hs₁⟩), rfl⟩
      · obtain ⟨e₁, -, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb hs
        exact ⟨e₁, mem_sideEdgesHalf_false.2 (Or.inr ⟨f', hf', Or.inr hs₁⟩), rfl⟩
  · rintro ⟨e, he, rfl⟩
    rcases mem_sideEdgesHalf_false.1 he with hp | ⟨f, hf, hs⟩
    · exact Or.inl ⟨e, hp, rfl⟩
    · refine Or.inr ⟨hatEdgeId ξ n f, rightFaces_image hc hg hq hf, ?_⟩
      rcases hs with hs | hs
      · exact Or.inl (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)
      · exact Or.inr (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)

end BipolarBusemann.Internal.Section4

end
