module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakQuad
public import BipolarBusemann.Internal.Section4.CompareMain
public import BipolarBusemann.Internal.KMSW.Cor26Census

/-!
# No leak (packet BD-G2), part 3: the region of `M_{0,∞}` does not leave `M̂_{n,∞}`

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`.

* `bdLeak_face_image` (**FI**): if the image `ι f̂` of a face of `M(ẑ)` is on the side `s` of an edge `e'` of
  `M_{0,∞}`, then `e' = ι ê` for an edge `ê` of `M(ẑ)` with `f̂` on its side `s`.  (The recorded faces of both
  maps have the same numbers of left and right edges, and `faceSide_hat_to_half0` maps one into the other.)
* `bdLeak_faces_image`: every face of the region of `M_{0,∞}` between `ι q` and the image of the barrier is the
  image of a face of the region of `M(ẑ)` between `q` and the barrier (induction on the dual chain, with
  **CL-seed** and **CL** of part 2).
* `noLeak_hat_of_barrier`: the no-leak statement `hNL` of `isQMost_half_to_hat_of_noLeak`, conditional on the
  barrier equality (G1) and for a good quadrant walk `ẑ` (`BeadGood`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

/-- The left (`s = false`) or right (`s = true`) edge list of a recorded face. -/
def bdSideList (rl : List ℕ × List ℕ) (s : Bool) : List ℕ := if s then rl.2 else rl.1

theorem mem_bdSideList {rl : List ℕ × List ℕ} {s : Bool} {e : ℕ} :
    e ∈ bdSideList rl s ↔ (if s then e ∈ rl.2 else e ∈ rl.1) := by
  cases s <;> simp [bdSideList]

/-- The numbers of left and right edges of the face recorded by a face step `(-x, y)`. -/
theorem bdSideList_newFace_length {s : KState} (hne : s.UL ≠ []) (x y : ℕ) (σ : Bool) :
    (bdSideList (newFace s x y) σ).length = if σ then y + 1 else x + 1 := by
  have hpos : 0 < s.UL.length := List.length_pos_iff.mpr hne
  cases σ
  · simp only [bdSideList, Bool.false_eq_true, ↓reduceIte, newFace, List.length_append, List.length_map,
      List.length_range, List.length_drop, KState.fm, KState.fj, KState.faceM, KState.faceJ]
    omega
  · simp [bdSideList, newFace]

theorem bdSideList_newFace_nodup {ζ : ℕ → Step} {t x y : ℕ} (hz : ζ t = Step.face x y) (σ : Bool) :
    (bdSideList (newFace (stageN ζ t) x y) σ).Nodup := by
  have h := Cor26.faceCycle_nodup (KState.good_stageN ζ (t + 1)) (newFace_mem hz)
  unfold KState.faceCycle at h
  obtain ⟨h1, h2, -⟩ := List.nodup_append.mp h
  cases σ
  · exact List.Nodup.of_map _ h1
  · exact List.nodup_reverse.mp (List.Nodup.of_map _ h2)

variable {ξ : ℤ → Step} {n : ℕ}

/-- **FI.**  The edges of `M_{0,∞}` on the boundary of the image of a face of `M(ẑ)` are images of the edges
of that face, on the same side. -/
theorem bdLeak_face_image (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {e₀ f : ℕ}
    {σ₀ : Bool} (h0 : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₀ σ₀ = some f) {e' : ℕ} {s : Bool}
    (h : faceSideHalf (shiftSeq ξ 0) e' s = some (hatEdgeId ξ n f)) :
    ∃ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e ∧ e' = hatEdgeId ξ n e ∧
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some f := by
  obtain ⟨t, x, y, hz, rfl, -⟩ := faceSide_origin _ h0
  rw [hatEdgeId_lam] at h
  obtain ⟨t₀, x₀, y₀, hz₀, hF₀, hmem₀⟩ := faceSide_origin _ h
  have ht₀ : t₀ = n + ph (shiftSeq ξ (n : ℤ)) t := by
    have := KState.lamId_inj _ hF₀
    simp only [jdict, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at this
    omega
  have hstep : shiftSeq ξ 0 t₀ = Zhat (shiftSeq ξ (n : ℤ)) t := by
    show ξ (0 + (t₀ : ℤ) + 1) = ξ ((n : ℤ) + (ph (shiftSeq ξ (n : ℤ)) t : ℕ) + 1)
    rw [ht₀]; push_cast; congr 1; ring
  have hz₀' : shiftSeq ξ 0 t₀ = Step.face x y := hstep.trans hz
  rw [hz₀'] at hz₀
  obtain ⟨rfl, rfl⟩ := Step.face.inj hz₀
  have hact : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e s = some (lamId (Zhat (shiftSeq ξ (n : ℤ))) (t + 1)) :=
    fun e he => faceSide_newFace _ hz (mem_bdSideList.mp he)
  have hA : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e := fun e he => bdLeak_quad_active hg (hact e he)
  have himg : ∀ e ∈ bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s,
      hatEdgeId ξ n e ∈ bdSideList (newFace (stageN (shiftSeq ξ 0) t₀) x y) s := by
    intro e he
    obtain ⟨i, rfl⟩ := hA e he
    have h1 := faceSide_hat_to_half0 hc (hact _ he)
    rw [hatEdgeId_lam ξ n (t + 1)] at h1
    obtain ⟨t₁, x₁, y₁, hz₁, hF₁, hmem₁⟩ := faceSide_origin _ h1
    have ht₁ : t₁ = t₀ := by
      have h2 := KState.lamId_inj _ hF₁
      have h3 := KState.lamId_inj _ hF₀
      omega
    subst ht₁
    rw [hz₀'] at hz₁
    obtain ⟨rfl, rfl⟩ := Step.face.inj hz₁
    exact mem_bdSideList.mpr hmem₁
  have hnd : ((bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map
      (hatEdgeId ξ n)).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hatEdgeId_inj ξ n hc (hA a ha) (hA b hb) hab)
      (bdSideList_newFace_nodup hz s)
  have hlen : (bdSideList (newFace (stageN (shiftSeq ξ 0) t₀) x y) s).length ≤
      ((bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map (hatEdgeId ξ n)).length := by
    rw [List.length_map, bdSideList_newFace_length (KState.good_stageN _ _).inv.wf.ne,
      bdSideList_newFace_length (KState.good_stageN _ _).inv.wf.ne]
  have hsub : (bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map (hatEdgeId ξ n) ⊆
      bdSideList (newFace (stageN (shiftSeq ξ 0) t₀) x y) s := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact himg a ha
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le hlen
  have hmem : e' ∈ (bdSideList (newFace (stageN (Zhat (shiftSeq ξ (n : ℤ))) t) x y) s).map
      (hatEdgeId ξ n) := hperm.symm.subset (mem_bdSideList.mpr hmem₀)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact ⟨e, hA e he, rfl, hact e he⟩

/-- Every face of a region is on a side of some edge. -/
theorem bdLeak_between_side {ζ : ℕ → Step} {P B : Set ℕ} {c : Bool} {f : ℕ}
    (hf : f ∈ BetweenFacesHalf ζ P B c) : ∃ e s, faceSideHalf ζ e s = some f := by
  obtain ⟨e, -, -, f₀, hf₀, hr⟩ := hf
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hstep⟩
  · exact ⟨e, _, hf₀⟩
  · rcases hstep with ⟨e', -, -, h2⟩ | ⟨e', -, h1, -⟩
    · exact ⟨e', _, h2⟩
    · exact ⟨e', _, h1⟩

/-- **The region of `M_{0,∞}` consists of images of faces of the region of `M(ẑ)`.** -/
theorem bdLeak_faces_image (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (left : Bool)
    (X : XDPKind) {x : ℕ} {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) x q) {f : ℕ}
    (hf : f ∈ BetweenFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
      (hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x) (!left)) :
    ∃ f' ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
      (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x) (!left), f = hatEdgeId ξ n f' := by
  obtain ⟨e, ⟨p, hp, rfl⟩, heB, f₀, hf₀, hr⟩ := hf
  have hpB : p ∉ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x := fun h => heB ⟨p, h, rfl⟩
  rw [Bool.not_not] at hf₀
  obtain ⟨g₀, hg₀⟩ := bdLeak_quad_seed hg X left hq hp hpB
  have hpact : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
    obtain ⟨i, rfl⟩ := hp; exact (hq.2.1 i).1
  obtain ⟨i, rfl⟩ := hpact
  have hf₀' : f₀ = hatEdgeId ξ n g₀ :=
    Option.some.inj (hf₀.symm.trans (faceSide_hat_to_half0 hc hg₀))
  subst hf₀'
  have hseed : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) (!(!left)) =
      some g₀ := by rw [Bool.not_not]; exact hg₀
  -- the invariant along the dual chain
  have main : ∃ f', f = hatEdgeId ξ n f' ∧ ReflTransGen (fun a b =>
      FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q ∪ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x) a b ∨
      FaceAdjHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q ∪ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x) b a)
        g₀ f' := by
    induction hr with
    | refl => exact ⟨g₀, rfl, ReflTransGen.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨b', rfl, hb'⟩ := ih
      have hbmem : b' ∈ BetweenFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
          (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x) (!left) := ⟨_, hp, hpB, g₀, hseed, hb'⟩
      obtain ⟨eb, sb, hsb⟩ := bdLeak_between_side hbmem
      have key : ∀ (e'' : ℕ) (s : Bool),
          e'' ∉ hatEdgeId ξ n '' Set.range q ∪ hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x →
          faceSideHalf (shiftSeq ξ 0) e'' s = some (hatEdgeId ξ n b') →
          faceSideHalf (shiftSeq ξ 0) e'' (!s) = some c →
          ∃ c' e₁, c = hatEdgeId ξ n c' ∧
            e₁ ∉ Set.range q ∪ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x ∧
            faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₁ s = some b' ∧
            faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e₁ (!s) = some c' := by
        intro e'' s hn h1 h2
        obtain ⟨e₁, he₁, rfl, hs₁⟩ := bdLeak_face_image hc hg hsb h1
        have hn₁ : e₁ ∉ Set.range q ∪ barEdges left (Zhat (shiftSeq ξ (n : ℤ))) x := by
          rintro (h | h)
          · exact hn (Or.inl ⟨e₁, h, rfl⟩)
          · exact hn (Or.inr ⟨e₁, h, rfl⟩)
        obtain ⟨c', hc'⟩ := bdLeak_quad_closed hg X left hq hbmem hn₁ hs₁
        obtain ⟨j, rfl⟩ := he₁
        exact ⟨c', _, Option.some.inj (h2.symm.trans (faceSide_hat_to_half0 hc hc')), hn₁, hs₁, hc'⟩
      rcases hstep with ⟨e'', hn, h1, h2⟩ | ⟨e'', hn, h1, h2⟩
      · obtain ⟨c', e₁, rfl, hn₁, hs₁, hc'⟩ := key e'' false hn h1 h2
        exact ⟨c', rfl, hb'.tail (Or.inl ⟨e₁, hn₁, hs₁, hc'⟩)⟩
      · obtain ⟨c', e₁, rfl, hn₁, hs₁, hc'⟩ := key e'' true hn h2 h1
        exact ⟨c', rfl, hb'.tail (Or.inr ⟨e₁, hn₁, hc', hs₁⟩)⟩
  obtain ⟨f', rfl, hf'⟩ := main
  exact ⟨f', ⟨_, hp, hpB, g₀, hseed, hf'⟩, rfl⟩

/-- **No leak (G2), conditional on the barrier equality (G1), for a good quadrant walk `ẑ`.**  An edge of
`M(ẑ)` whose image lies in the region of `M_{0,∞}` between `ι q` and the barrier lies in the region of `M(ẑ)`
between `q` and the barrier.  This is the hypothesis `hNL` of `isQMost_half_to_hat_of_noLeak`. -/
theorem noLeak_hat_of_barrier (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (left : Bool)
    (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (hB : barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
      hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
      ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
        hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
          (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
        e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
          (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left) := by
  intro q hq e he h
  rw [hB] at h
  rcases h with h1 | h1 | ⟨f, hf, hs⟩
  · obtain ⟨p, hp, hpe⟩ := h1
    have hpa : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
      obtain ⟨i, rfl⟩ := hp; exact (hq.2.1 i).1
    exact Or.inl (hatEdgeId_inj ξ n hc hpa he hpe ▸ hp)
  · obtain ⟨p, hp, hpe⟩ := h1
    exact Or.inr (Or.inl (hatEdgeId_inj ξ n hc (barrier_active _ _ _ _ hp) he hpe ▸ hp))
  · obtain ⟨f', hf', rfl⟩ := bdLeak_faces_image hc hg left X hq hf
    obtain ⟨eb, sb, hsb⟩ := bdLeak_between_side hf'
    refine Or.inr (Or.inr ⟨f', hf', ?_⟩)
    rcases hs with hs | hs
    · obtain ⟨e₁, he₁, heq, hs₁⟩ := bdLeak_face_image hc hg hsb hs
      exact Or.inl (hatEdgeId_inj ξ n hc he he₁ heq ▸ hs₁)
    · obtain ⟨e₁, he₁, heq, hs₁⟩ := bdLeak_face_image hc hg hsb hs
      exact Or.inr (hatEdgeId_inj ξ n hc he he₁ heq ▸ hs₁)

end BipolarBusemann.Internal.Section4

end
