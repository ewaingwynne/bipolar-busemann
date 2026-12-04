module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.BdDictG1
public import BipolarBusemann.Internal.Section4.BdDictFinal2
public import BipolarBusemann.Internal.Section4.CompareFace
public import BipolarBusemann.Internal.Section4.SliceClassCond

/-!
# `HQuadCompare` (packet T6bF-2), part 3: the slice region of `M_{0,∞}` is the image of that of `M̂_{0,∞}`

For a good quadrant walk `ẑ = Zhat (shiftSeq ξ n)` and `ι = hatEdgeId ξ n`:

* `bfh_forward`: the region `BetweenFacesHalf` of the quadrant between active paths maps into the region of
  `M_{0,∞}` between the images (the converse is `bdLeak_faces_image`);
* `bfh_face_active`: faces of the region of the quadrant are active ids;
* `bfh_image_iff`: for an active face `f̂`, `ι f̂` is in the region of `M_{0,∞}` iff `f̂` is in the one of `ẑ`;
* `sliceDSet_hat_image`: the edge set of the slice of `M_{0,∞}` is the image of the one of `ẑ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- Faces of a region between paths in a good quadrant walk are active ids. -/
theorem bfh_face_active (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {P B : Set ℕ} {c : Bool}
    {f : ℕ} (hf : f ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c) :
    IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) f := by
  obtain ⟨e, s, hs⟩ := bdLeak_between_side hf
  obtain ⟨i, rfl⟩ := bdLeak_quad_active hg hs
  obtain ⟨j, rfl, -⟩ := faceSide_hat_to_prime hc hs
  exact ⟨j, rfl⟩

/-- **Forward image of the region.** -/
theorem bfh_forward (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {P B : Set ℕ}
    (hP : ∀ e ∈ P, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hB : ∀ e ∈ B, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {c : Bool} {f : ℕ}
    (hf : f ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c) :
    hatEdgeId ξ n f ∈ BetweenFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' P) (hatEdgeId ξ n '' B) c := by
  obtain ⟨e, he, heB, f₀, hf₀, hr⟩ := hf
  have hea := hP e he
  obtain ⟨i, rfl⟩ := hea
  refine ⟨hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i), ⟨_, he, rfl⟩, ?_,
    hatEdgeId ξ n f₀, faceSide_hat_to_half0 hc hf₀, ?_⟩
  · rintro ⟨b, hb, hbe⟩
    exact heB (hatEdgeId_inj ξ n hc (hB b hb) ⟨i, rfl⟩ hbe ▸ hb)
  · induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c' _ hstep ih =>
      refine ih.tail ?_
      have key : ∀ (b' c'' : ℕ), FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (P ∪ B) b' c'' →
          FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' P ∪ hatEdgeId ξ n '' B)
            (hatEdgeId ξ n b') (hatEdgeId ξ n c'') := by
        rintro b' c'' ⟨e', he', h1, h2⟩
        obtain ⟨j, rfl⟩ := bdLeak_quad_active hg h1
        refine ⟨_, ?_, faceSide_hat_to_half0 hc h1, faceSide_hat_to_half0 hc h2⟩
        rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
        · exact he' (Or.inl (hatEdgeId_inj ξ n hc (hP s hs) ⟨j, rfl⟩ hse ▸ hs))
        · exact he' (Or.inr (hatEdgeId_inj ξ n hc (hB s hs) ⟨j, rfl⟩ hse ▸ hs))
      rcases hstep with h | h
      · exact Or.inl (key _ _ h)
      · exact Or.inr (key _ _ h)

/-- **The image of an active face lies in the region of `M_{0,∞}` iff the face lies in the region of `ẑ`**
(left barrier case `left = false`: the barrier of the region is the leftmost path). -/
theorem bfh_image_iff {y : ℕ} (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (X : XDPKind)
    {x : ℕ} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x q)
    (hB : barEdges false (shiftSeq ξ 0) y = hatEdgeId ξ n '' barEdges false (Zhat (shiftSeq ξ (n : ℤ))) x)
    {f : ℕ} (hfa : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) f) :
    hatEdgeId ξ n f ∈ BetweenFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
      (barEdges false (shiftSeq ξ 0) y) true ↔
    f ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
      (barEdges false (Zhat (shiftSeq ξ (n : ℤ))) x) true := by
  rw [hB]
  constructor
  · intro h
    obtain ⟨f', hf', hff⟩ := bdLeak_faces_image hc hg false X hq h
    have := hatEdgeId_inj ξ n hc hfa (bfh_face_active hc hg hf') hff
    rw [this]; exact hf'
  · intro h
    exact bfh_forward hc hg (by rintro _ ⟨m, rfl⟩; exact (hq.2.1 m).1)
      (fun e he => barrier_active _ _ _ _ he) h

end BipolarBusemann.Internal.Section4

end
