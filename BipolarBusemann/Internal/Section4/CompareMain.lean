module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareStart
public import BipolarBusemann.Internal.Section4.CompareFace
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 6: `IsQMostGeodesic`

Unconditional: the regions of `M̂` map into the regions of `M_{0,∞}` (`betweenFaces_map`), and
`barrier_active` (the barrier paths consist of active edges).

Conditional helpers (distinct names, `_of_barrier`, `_of_noLeak`): the hypothesis `hB` is the equality of the
barrier of `M_{0,∞}` with the image of the barrier of `M(ẑ)`; `hNL` is the converse inclusion of regions
(no face of the region leaves `M̂`).  Both are planar facts that are NOT proved in this packet.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

theorem rightPathHalf_active (ζ : ℕ → Step) : ∀ (m x e : ℕ), rightPathHalf ζ m x = some e →
    IsActiveEdge ζ e := by
  intro m
  induction m with
  | zero => intro x e h; exact (rightOutHalf_spec ζ h).1
  | succ m ih =>
    intro x e h
    obtain ⟨e', -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    exact ih w e h3

theorem leftPathHalf_active (ζ : ℕ → Step) : ∀ (m x e : ℕ), leftPathHalf ζ m x = some e →
    IsActiveEdge ζ e := by
  intro m
  induction m with
  | zero => intro x e h; exact (leftOutHalf_spec ζ h).1
  | succ m ih =>
    intro x e h
    obtain ⟨e', -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    exact ih w e h3

/-- The barrier of Definition 3.5. -/
def barEdges (left : Bool) (ζ : ℕ → Step) (x : ℕ) : Set ℕ :=
  if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x

theorem barrier_active (left : Bool) (ζ : ℕ → Step) (x e : ℕ) (h : e ∈ barEdges left ζ x) :
    IsActiveEdge ζ e := by
  unfold barEdges at h
  cases left
  · obtain ⟨m, hm⟩ := h
    exact leftPathHalf_active ζ m x e hm
  · obtain ⟨m, hm⟩ := h
    exact rightPathHalf_active ζ m x e hm

variable (hc : CmpCtx ξ n)

include hc in
theorem notin_image {S : Set ℕ} (hS : ∀ e ∈ S, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {e : ℕ}
    (he : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) (hn : e ∉ S) : hatEdgeId ξ n e ∉ hatEdgeId ξ n '' S := by
  rintro ⟨s, hs, h⟩
  exact hn (hatEdgeId_inj ξ n hc (hS s hs) he h ▸ hs)

include hc in
/-- **The regions of `M̂` map into the regions of `M_{0,∞}`** (faces of `M̂` are faces of `M_{0,∞}`). -/
theorem betweenFaces_map {P B : Set ℕ} (hP : ∀ e ∈ P, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e)
    (hB : ∀ e ∈ B, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) (c : Bool) {f : ℕ}
    (hf : f ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) P B c) :
    hatEdgeId ξ n f ∈ BetweenFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' P) (hatEdgeId ξ n '' B) c := by
  obtain ⟨e, heP, heB, f₀, hf₀, hr⟩ := hf
  obtain ⟨i, rfl⟩ := hP e heP
  refine ⟨hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i), ⟨_, heP, rfl⟩,
    notin_image hc hB ⟨i, rfl⟩ heB, hatEdgeId ξ n f₀, faceSide_hat_to_half0 hc hf₀, ?_⟩
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    have key : ∀ {a b : ℕ}, FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (P ∪ B) a b →
        FaceAdjHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' P ∪ hatEdgeId ξ n '' B) (hatEdgeId ξ n a)
          (hatEdgeId ξ n b) := by
      rintro a b ⟨e', hn, h1, h2⟩
      obtain ⟨k, rfl⟩ := active_of_faceSides _ h1 h2
      have hact : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) k) := ⟨k, rfl⟩
      refine ⟨hatEdgeId ξ n _, ?_, faceSide_hat_to_half0 hc h1, faceSide_hat_to_half0 hc h2⟩
      rintro (h | h)
      · exact notin_image hc hP hact (fun h' => hn (Or.inl h')) h
      · exact notin_image hc hB hact (fun h' => hn (Or.inr h')) h
    rcases hs with h | h
    · exact Or.inl (key h)
    · exact Or.inr (key h)

include hc in
/-- Existence half of the comparison, conditional on the barrier equality `hB`. -/
theorem isQMost_hat_to_half_of_barrier (left : Bool) (X : XDPKind)
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (hB : barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1)
    (p : ℕ → ℕ) (h : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p) :
    IsQMostGeodesic left X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 (fun i => hatEdgeId ξ n (p i)) := by
  obtain ⟨hg, hq⟩ := h
  refine ⟨isInfGeodesic_hat_to_half hc X a ha p hg, fun p' hp' i => ?_⟩
  obtain ⟨q, hq', hqg⟩ := isInfGeodesic_half_to_hat hc X a ha p' hp'
  have hmem := hq q hqg i
  have hPa : ∀ e ∈ Set.range p, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e := by
    rintro _ ⟨m, rfl⟩; exact (hg.2.1 m).1
  have hBa : ∀ e ∈ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1,
      IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e := fun e he => barrier_active _ _ _ _ he
  have hbar : (if left then rightPathEdgesHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1
      else leftPathEdgesHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) =
      hatEdgeId ξ n '' (if left then rightPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1
        else leftPathEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1) := hB
  rw [hq' i, hbar]
  have hrange : Set.range (fun i => hatEdgeId ξ n (p i)) = hatEdgeId ξ n '' Set.range p := by
    ext x; simp [Set.mem_image, eq_comm]
  rw [hrange]
  rcases hmem with h1 | h1 | ⟨f, hf, hs⟩
  · exact Or.inl (by rw [← hrange]; obtain ⟨m, hm⟩ := h1; exact ⟨m, by show hatEdgeId ξ n (p m) = _; rw [hm]⟩)
  · exact Or.inr (Or.inl ⟨_, h1, rfl⟩)
  · refine Or.inr (Or.inr ⟨hatEdgeId ξ n f, ?_, ?_⟩)
    · exact betweenFaces_map hc hPa (by simpa [barEdges] using hBa) _ hf
    · obtain ⟨k, hk⟩ := (hqg.2.1 i).1
      rcases hs with hs | hs
      · left; rw [← hk] at hs ⊢; exact faceSide_hat_to_half0 hc hs
      · right; rw [← hk] at hs ⊢; exact faceSide_hat_to_half0 hc hs


include hc in
/-- Uniqueness half of the comparison, conditional on `hNL`: an edge of `M̂`
that lies in the region of `M_{0,∞}` between `ι q` and the barrier lies in the region of `M(ẑ)`. -/
theorem isQMost_half_to_hat_of_noLeak (left : Bool) (X : XDPKind)
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (hNL : ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
      ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
        hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
          (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
        e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
          (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left))
    (q : ℕ → ℕ) (hqg : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q)
    (h : IsQMostGeodesic left X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 (fun i => hatEdgeId ξ n (q i))) :
    IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q := by
  refine ⟨hqg, fun q' hq' i => ?_⟩
  have hrange : Set.range (fun i => hatEdgeId ξ n (q i)) = hatEdgeId ξ n '' Set.range q := by
    ext x; simp [Set.mem_image, eq_comm]
  have h1 := h.2 _ (isInfGeodesic_hat_to_half hc X a ha q' hq') i
  rw [hrange] at h1
  exact hNL q hqg _ (hq'.2.1 i).1 h1

include hc in
/-- Existence and uniqueness transfer from `M(ẑ)` to `M_{0,∞}` (conditional on `hB`, `hNL`). -/
theorem existsUnique_half_of_hat (left : Bool) (X : XDPKind)
    (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (hB : barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1)
    (hNL : ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
      ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
        hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
          (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
        e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
          (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left))
    (hex : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q) :
    ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 p := by
  obtain ⟨q, hq, hu⟩ := hex
  refine ⟨fun i => hatEdgeId ξ n (q i), isQMost_hat_to_half_of_barrier hc left X a ha hB q hq, ?_⟩
  intro p hp
  obtain ⟨q', hq', hqg⟩ := isInfGeodesic_half_to_hat hc X a ha p hp.1
  have : p = fun i => hatEdgeId ξ n (q' i) := funext hq'
  subst this
  have := hu q' (isQMost_half_to_hat_of_noLeak hc left X a ha hNL q' hqg hp)
  subst this
  rfl

end BipolarBusemann.Internal.Section4

end
