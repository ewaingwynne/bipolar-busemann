module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodSides

/-!
# No leak (packet BD-G2), part 1: finite planar lemmas

For a bipolar map `M`, an extension `Lx`, and dart lists `g`, `R` with `Lx ++ g`, `Lx ++ R` simple source-sink
paths and `g` in the closed `!c`-side of `Lx ++ R`:

* `bdLeak_seed_not_outer`: the seed side of a dart of `g` outside `R` is not the external face;
* `bdLeak_region_not_outer`: a dart outside `g ∪ R` whose face is a region face (`RegionFacesC M c g R`) does
  not have the external face on its other side.

Both follow from the side colouring of a simple source-sink path: a boundary dart of the left (resp. right)
boundary path has no right (resp. left) face of the path on its inner side.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- A forward dart off a simple source-sink path `P` whose right face is a right face of `P` does not have
the external face on its left. -/
theorem bdLeak_outer_right (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {z : Fin N}
    (hzP : z ∉ P) (hαP : M.edgeInv z ∉ P) (hz : M.tail z)
    (hR : faceOf M (M.edgeInv z) ∈ RightFaces M P) : ¬ M.IsOuter z := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  intro ho
  rcases outer_mem_arcs hm ho with hu | hl
  · have h1 := hs.1 z (Or.inl hu)
    have h2 := hs.2.2.2 z (fun h => h.elim hzP hαP)
    have h3 := rset_subset hs (rset_of_mem_rightFaces hR rfl)
    rw [h2, h1] at h3
    exact absurd h3 (by decide)
  · exact hl.2.1 hz

/-- A forward dart off a simple source-sink path `P` whose left face is a left face of `P` does not have
the external face on its right. -/
theorem bdLeak_outer_left (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {z : Fin N}
    (hzP : z ∉ P) (hαP : M.edgeInv z ∉ P) (hz : M.tail z)
    (hL : faceOf M z ∈ LeftFaces M P) : ¬ M.IsOuter (M.edgeInv z) := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  have hnt : ¬ M.tail (M.edgeInv z) := (FaceShape.tail_edgeInv hm z).not.mpr (not_not.mpr hz)
  intro ho
  rcases outer_mem_arcs hm ho with hu | hl
  · exact hnt (ulDarts_tail hu)
  · have h1 := hs.2.1 _ (Or.inl hl)
    have h2 := hs.2.2.2 z (fun h => h.elim hzP hαP)
    have h3 := lset_subset hs (lset_of_mem_leftFaces hL rfl)
    rw [← h2, h1] at h3
    exact absurd h3 (by decide)

section Strip

variable (hB : IsBipolar M) {Lx g R : List (Fin N)} (hA : IsSSPath M (Lx ++ g))
  (hBp : IsSSPath M (Lx ++ R)) (c : Bool) (hg : ∀ d ∈ g, d ∈ SideDarts M (Lx ++ R) (!c))

include hB hA hBp hg in
/-- **CL-seed, finite form.**  The seed side of a dart of `g` outside `R` is not external. -/
theorem bdLeak_seed_not_outer {d : Fin N} (hdg : d ∈ g) (hdR : d ∉ R) :
    ¬ M.IsOuter (seedDart M c d) := by
  have hm := hB.noMissing
  have hdLx : d ∉ Lx := by
    intro h
    have := IsSimplePath.nodup hA.choose_spec.choose_spec.2.2.2
    exact (List.nodup_append.mp this).2.2 d h d hdg rfl
  have hdB : d ∉ Lx ++ R := by simp [hdLx, hdR]
  have htd : M.tail d := tail_of_ssPath hA (List.mem_append_right _ hdg)
  have hnt : ¬ M.tail (M.edgeInv d) := (FaceShape.tail_edgeInv hm d).not.mpr (not_not.mpr htd)
  have hαB : M.edgeInv d ∉ Lx ++ R := fun h => hnt (tail_of_ssPath hBp h)
  have hs := hg d hdg
  cases c
  · simp only [seedDart, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_false] at hs
    rw [mem_sideDarts_true_iff] at hs
    rcases hs with h | h | ⟨q, hq, d', hd', hd | hd⟩
    · exact absurd h hdB
    · exact absurd h hαB
    · subst hd; subst hd'
      exact bdLeak_outer_left hB hBp hdB hαB htd hq
    · have : d' = M.edgeInv d := by rw [hd, M.edgeInv_invol]
      subst this
      intro ho
      exact hq.1 (by rw [← hd']; exact (isOuterFace_faceOf _).mpr ho)
  · simp only [seedDart, ↓reduceIte]
    simp only [Bool.not_true] at hs
    rw [mem_sideDarts_false_iff] at hs
    rcases hs with h | h | ⟨q, hq, d', hd', hd | hd⟩
    · exact absurd h hdB
    · exact absurd h hαB
    · subst hd; subst hd'
      intro ho
      exact hq.1 ((isOuterFace_faceOf _).mpr ho)
    · have : d' = M.edgeInv d := by rw [hd, M.edgeInv_invol]
      subst this
      exact bdLeak_outer_right hB hBp hdB hαB htd (by rw [hd']; exact hq)

include hB hA hBp hg in
/-- **CL, finite form.**  A dart outside `g ∪ R` on the boundary of a region face does not have the external
face on its other side. -/
theorem bdLeak_region_not_outer {d : Fin N} (hq : faceOf M d ∈ RegionFacesC M c g R)
    (hW : d ∉ g ++ R) (hαW : M.edgeInv d ∉ g ++ R) : ¬ M.IsOuter (M.edgeInv d) := by
  have hm := hB.noMissing
  have hdo : ¬ M.IsOuter d := (isOuterFace_faceOf _).not.mp (regionFacesC_not_outer hq)
  simp only [List.mem_append, not_or] at hW hαW
  have htt : M.tail (M.edgeInv d) ↔ ¬ M.tail d := FaceShape.tail_edgeInv hm d
  cases c
  · have hsub := region_sub hB hA hBp (by simpa using hg) (by rw [← regionFacesC_false]; exact hq)
    obtain ⟨hRf, hLf⟩ := hsub
    have h1 : d ∉ Lx := fun h => Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hA)
      (mem_leftFaces_of_mem (List.mem_append_left _ h) hdo) hRf
    have h2 : M.edgeInv d ∉ Lx := fun h => Set.disjoint_left.mp
      (leftFaces_disjoint_rightFaces hB hBp) hLf
      (by have := mem_rightFaces_of_mem (List.mem_append_left R h) (by rw [M.edgeInv_invol]; exact hdo)
          rwa [M.edgeInv_invol] at this)
    by_cases ht : M.tail d
    · exact bdLeak_outer_left hB hBp (by simp [h1, hW.2]) (by simp [h2, hαW.2]) ht hLf
    · have := bdLeak_outer_right hB hA (z := M.edgeInv d) (by simp [h2, hαW.1])
        (by rw [M.edgeInv_invol]; simp [h1, hW.1]) (htt.mpr ht) (by rw [M.edgeInv_invol]; exact hRf)
      exact this
  · have hsub := region_sub_left hB hA hBp (by simpa using hg) hq
    obtain ⟨hLf, hRf⟩ := hsub
    have h1 : d ∉ Lx := fun h => Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hBp)
      (mem_leftFaces_of_mem (List.mem_append_left _ h) hdo) hRf
    have h2 : M.edgeInv d ∉ Lx := fun h => Set.disjoint_left.mp
      (leftFaces_disjoint_rightFaces hB hA) hLf
      (by have := mem_rightFaces_of_mem (List.mem_append_left g h) (by rw [M.edgeInv_invol]; exact hdo)
          rwa [M.edgeInv_invol] at this)
    by_cases ht : M.tail d
    · exact bdLeak_outer_left hB hA (by simp [h1, hW.1]) (by simp [h2, hαW.1]) ht hLf
    · have := bdLeak_outer_right hB hBp (z := M.edgeInv d) (by simp [h2, hαW.2])
        (by rw [M.edgeInv_invol]; simp [h1, hW.2]) (htt.mpr ht) (by rw [M.edgeInv_invol]; exact hRf)
      exact this

end Strip

end BipolarBusemann.Internal.Section4

end
