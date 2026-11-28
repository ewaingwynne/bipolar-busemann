/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37GeodRestrict

/-!
# Prop 3.7, geometry, step 3: the closed sides of `P̂` on a bead (packet G5b; S37.6)

For a bead `M` of a cut stage `m` (`K : KIso (stageN ζ m) M`) and a dart path `g` of `M` whose
edge ids are the old edges of an infinite path `P`, the frozen closed side
`SideEdgesHalf ζ P side` of the infinite map restricted to the bead is the closed side
`SideDarts M g side` of the finite map:

* `regionFacesC_nil`: `RegionFacesC M side g []` is `LeftFaces M g` (resp. `RightFaces M g`);
* `sideEdgesHalf_eq_between`: `SideEdgesHalf ζ P side = BetweenEdgesHalf ζ P ∅ side`;
* `eid_mem_sideEdges_iff`: `eid K d ∈ SideEdgesHalf ζ P side ↔ d ∈ SideDarts M g side`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem faceAdj_symm {W : List (Fin N)} {q q' : MapFace M} (h : FaceAdj M W q q') : FaceAdj M W q' q := by
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨M.edgeInv d, h2, by rw [M.edgeInv_invol]; exact h1, h4, h3, h6, by rw [M.edgeInv_invol]; exact h5⟩

theorem rtg_regionAdj_iff {W : List (Fin N)} {q q' : MapFace M} :
    Relation.ReflTransGen (RegionAdj M W) q q' ↔ Relation.ReflTransGen (FaceAdj M W) q q' := by
  constructor
  · intro h
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) q q' h
    rcases hab with h | h
    · exact h
    · exact faceAdj_symm h
  · intro h
    exact Relation.ReflTransGen.mono (fun a b hab => Or.inl hab) q q' h

/-- The faces `RegionFacesC M side g []` are the left (resp. right) faces of `g`. -/
theorem regionFacesC_nil (side : Bool) (g : List (Fin N)) :
    RegionFacesC M side g [] = if side then LeftFaces M g else RightFaces M g := by
  ext q
  cases side
  · change q ∈ RegionFacesC M false g [] ↔ q ∈ RightFaces M g
    constructor
    · intro hq
      have hq' := hq
      obtain ⟨d, hd, -, hno, hr⟩ := hq'
      refine ⟨regionFacesC_not_outer hq, d, hd, ?_⟩
      simp only [seedDart, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hr
      exact rtg_regionAdj_iff.mp hr
    · rintro ⟨hqo, d, hd, hr⟩
      refine ⟨d, hd, List.not_mem_nil, ?_, ?_⟩
      · simp only [seedDart, Bool.false_eq_true, ↓reduceIte]
        rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hstep, -⟩
        · rw [h]; exact hqo
        · obtain ⟨e, -, -, h3, -⟩ := hstep; exact h3
      · simp only [seedDart, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact rtg_regionAdj_iff.mpr hr
  · change q ∈ RegionFacesC M true g [] ↔ q ∈ LeftFaces M g
    constructor
    · intro hq
      have hq' := hq
      obtain ⟨d, hd, -, hno, hr⟩ := hq'
      refine ⟨regionFacesC_not_outer hq, d, hd, ?_⟩
      simp only [seedDart, ↓reduceIte, List.append_nil] at hr
      exact rtg_regionAdj_iff.mp hr
    · rintro ⟨hqo, d, hd, hr⟩
      refine ⟨d, hd, List.not_mem_nil, ?_, ?_⟩
      · simp only [seedDart, ↓reduceIte]
        rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hstep, -⟩
        · rw [h]; exact hqo
        · obtain ⟨e, -, -, h3, -⟩ := hstep; exact h3
      · simp only [seedDart, ↓reduceIte, List.append_nil]
        exact rtg_regionAdj_iff.mpr hr

theorem sideEdgesHalf_eq_between (ζ : ℕ → Step) (P : Set ℕ) (side : Bool) :
    SideEdgesHalf ζ P side = BetweenEdgesHalf ζ P ∅ side := by
  have hf : (if side then LeftFacesHalf ζ P else RightFacesHalf ζ P) = BetweenFacesHalf ζ P ∅ side := by
    cases side
    · ext f
      simp only [Bool.false_eq_true, ↓reduceIte, RightFacesHalf, BetweenFacesHalf, Set.union_empty,
        Set.mem_empty_iff_false, not_false_eq_true, true_and, Bool.not_false, Set.mem_ofPred_eq]
    · ext f
      simp only [↓reduceIte, LeftFacesHalf, BetweenFacesHalf, Set.union_empty,
        Set.mem_empty_iff_false, not_false_eq_true, true_and, Bool.not_true, Set.mem_ofPred_eq]
  ext e
  unfold SideEdgesHalf BetweenEdgesHalf
  rw [hf]
  simp only [Set.mem_empty_iff_false, false_or, Set.mem_ofPred_eq]

/-- **The closed side of an infinite path on a bead.**  The edges of the closed side of the infinite path
`P` of `M_{0,∞}` that are old edges of the bead `M` are the edges of the closed side `SideDarts M g side`
of the dart path `g` whose old edges are those of `P`. -/
theorem eid_mem_sideEdges_iff (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (hB : ζ ∈ quadB (m + 1)) (K : KIso (stageN ζ m) M) (hm : ∀ d, ¬ M.missing d)
    {g : List (Fin N)} (hgt : ∀ d ∈ g, M.tail d) {P : Set ℕ}
    (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid K d = e)) (side : Bool) (d : Fin N) :
    eid K d ∈ SideEdgesHalf ζ P side ↔ d ∈ SideDarts M g side := by
  rw [sideEdgesHalf_eq_between]
  have hBs : ∀ e, e < m + 1 → (e ∈ (∅ : Set ℕ) ↔ ∃ d ∈ ([] : List (Fin N)), eid K d = e) := by
    intro e _
    simp
  have h := between_iff hL hA hB K hP hBs hm hgt (R := []) (fun d hd => absurd hd List.not_mem_nil)
    side d
  rw [h, regionFacesC_nil]
  unfold SideDarts
  simp only [List.not_mem_nil, false_or, Set.mem_ofPred_eq]

end BipolarBusemann.Internal.Quadrant

end
