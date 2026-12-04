module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedMain
public import BipolarBusemann.Internal.Section4.Lemma413Main
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.RigidHdetSetRight

/-!
# `BallDet` set identifications, part 7: left faces and the `S_1` dictionary (packet BD-S)

* `leftFaces_image`: the image of a left face of `q` in `M(ẑ)` is a left face of `ι ∘ q`.
* `F1_of_hat_face`: a face of `M(ẑ)` is an `S_1` face of `M_{n,∞}` (`F1`).
* `faceSide_left_prime_to_hat`: an `S_1` face on the left of `λ_{jdict i}` is a face of `M(ẑ)` on the left of `λ̂_i`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- Every left face of a path is on a side of some edge. -/
theorem leftFaces_side {ζ : ℕ → Step} {P : Set ℕ} {f : ℕ} (hf : f ∈ LeftFacesHalf ζ P) :
    ∃ e s, faceSideHalf ζ e s = some f := by
  obtain ⟨e, -, f₀, hf₀, hr⟩ := hf
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hstep⟩
  · exact ⟨e, _, hf₀⟩
  · rcases hstep with ⟨e', -, -, h2⟩ | ⟨e', -, h1, -⟩
    · exact ⟨e', _, h2⟩
    · exact ⟨e', _, h1⟩

/-- Crossing an edge off `P` stays in the left faces of `P`. -/
theorem leftFaces_cross {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} (he : e ∉ P) {a b : ℕ} (s : Bool)
    (ha : faceSideHalf ζ e s = some a) (hb : faceSideHalf ζ e (!s) = some b)
    (hR : a ∈ LeftFacesHalf ζ P) : b ∈ LeftFacesHalf ζ P := by
  obtain ⟨e0, he0, f0, hf0, hr⟩ := hR
  refine ⟨e0, he0, f0, hf0, ?_⟩
  cases s
  · exact hr.tail (Or.inl ⟨e, he, ha, by simpa using hb⟩)
  · exact hr.tail (Or.inr ⟨e, he, by simpa using hb, ha⟩)

/-- The image of a left face of `q` in `M(ẑ)` is a left face of `ι ∘ q` in `M_{0,∞}`. -/
theorem leftFaces_image (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {x : ℕ} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x q) {f : ℕ}
    (hf : f ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)) :
    hatEdgeId ξ n f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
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

variable (hc : CmpCtx ξ n)

include hc in
/-- A face of `M(ẑ)` is an `S_1` face of `M_{n,∞}`: `λ̂_{t'+1} ↦ λ_{jdict (t'+1)}`. -/
theorem F1_of_hat_face {e F : ℕ} {σ : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e σ = some F) :
    ∃ j, F = lamId (Zhat (shiftSeq ξ (n : ℤ))) j ∧ F1 (shiftSeq ξ (n : ℤ))
      (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) j)) := by
  obtain ⟨t', x, y, hz, hF, -⟩ := faceSide_origin _ h
  refine ⟨t' + 1, hF, ph (shiftSeq ξ (n : ℤ)) t', x, y, ?_, ?_, ?_⟩
  · exact (idxSet_iff _ _).mp (ph_mem hc.hL hc.hR t')
  · exact hz
  · simp [jdict]

/-- **Left analogue of (R2).**  An `S_1` face of `M(ζ)` on the left of the edge `λ_{jdict ζ i}` is a face of
`M(Zhat ζ)` on the left of `λ̂_i`. -/
theorem faceSide_left_prime_to_hat {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) {i t x y : ℕ} (hT : T1 ζ (t + 1)) (hz : ζ t = Step.face x y)
    (hmem : lamId ζ (jdict ζ i) ∈ (newFace (stageN ζ t) x y).1) :
    ∃ g, faceSideHalf (Zhat ζ) (lamId (Zhat ζ) i) false = some g := by
  obtain ⟨hnS, hzh⟩ := nS_succ_of_T1 hT
  have hzh' : Zhat ζ (nS ζ t) = Step.face x y := hzh.trans hz
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR (max i (nS ζ t + 1)) (t + 1)
  have hi : i ≤ nS ζ k := (le_max_left _ _).trans hM
  have hT1 : nS ζ t + 1 ≤ nS ζ k := (le_max_right _ _).trans hM
  have hrl : newFace (stageN (Zhat ζ) (nS ζ t)) x y ∈ (stageN (Zhat ζ) (nS ζ k)).faces :=
    (stage_faces_prefix _ hT1).subset (newFace_mem hzh')
  have hmap := hd.faces _ hrl
  obtain ⟨t', x', y', -, hz', heq⟩ := face_origin _ k _ hmap
  have hhead := newFace_head hzh'
  have hhead' := newFace_head hz'
  rw [← heq] at hhead'
  simp only [List.head?_map, hhead, Option.map_some] at hhead'
  have hι : ι (lamId (Zhat ζ) (nS ζ t + 1)) = lamId ζ (t' + 1) := Option.some.inj hhead'
  rw [hC (nS ζ t + 1) hT1, jdict_nS_succ hT] at hι
  have htt : t = t' := by have := lamId_inj ζ hι; omega
  subst htt
  rw [hz] at hz'
  obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
  rw [← heq] at hmem
  obtain ⟨a, ha, hia⟩ := List.mem_map.mp hmem
  have halt : a < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    (good_stageN (Zhat ζ) (nS ζ k)).inv.wf.face_lt hrl a (by simp [ha])
  have hilt : lamId (Zhat ζ) i < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (lamId_lt _ i) (stageN_E_mono _ hi)
  have hai : a = lamId (Zhat ζ) i := hd.inj _ _ halt hilt (hia.trans (hC i hi).symm)
  subst hai
  exact ⟨_, faceSide_newFace (Zhat ζ) hzh' (right := false) (by simpa using ha)⟩

end BipolarBusemann.Internal.Section4

end
