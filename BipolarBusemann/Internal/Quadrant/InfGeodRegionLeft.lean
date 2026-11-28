module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodRegion

/-!
# The finite region left of the geodesic, right of the barrier (packet G4b, part 1b)

The mirror image of `InfGeodRegion` for `c = true`: `Lx ++ g` and `Lx ++ R` simple source-sink paths with
`g` in the closed right side of `Lx ++ R` (the barrier `R` is the leftmost directed path).  The faces left of
`Lx ++ g` and right of `Lx ++ R` are the faces of `RegionFacesC M true g R` (`region_iff_left`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

section StripLeft

variable (hB : IsBipolar M) {Lx g R : List (Fin N)} (hA : IsSSPath M (Lx ++ g))
  (hBp : IsSSPath M (Lx ++ R)) (hg : ∀ d ∈ g, d ∈ SideDarts M (Lx ++ R) false)

include hB hA hBp hg in
theorem seed_mem_left {d : Fin N} (hdg : d ∈ g) (hdR : d ∉ R) (hno : ¬ M.IsOuter d) :
    faceOf M d ∈ LeftFaces M (Lx ++ g) ∩ RightFaces M (Lx ++ R) := by
  have hm := hB.noMissing
  refine ⟨mem_leftFaces_of_mem (List.mem_append_right _ hdg) hno, ?_⟩
  have hdLx : d ∉ Lx := by
    intro h
    have := IsSimplePath.nodup hA.choose_spec.choose_spec.2.2.2
    exact (List.nodup_append.mp this).2.2 d h d hdg rfl
  have hdB : d ∉ Lx ++ R := by simp [hdLx, hdR]
  have htd : M.tail d := tail_of_ssPath hA (List.mem_append_right _ hdg)
  have hnt : ¬ M.tail (M.edgeInv d) := (FaceShape.tail_edgeInv hm d).not.mpr (not_not.mpr htd)
  have hαB : M.edgeInv d ∉ Lx ++ R := fun h => hnt (tail_of_ssPath hBp h)
  have hs := hg d hdg
  rw [mem_sideDarts_false_iff] at hs
  rcases hs with h | h | ⟨q, hq, d', hd', hd | hd⟩
  · exact absurd h hdB
  · exact absurd h hαB
  · subst hd; subst hd'; exact hq
  · have : d' = M.edgeInv d := by rw [hd, M.edgeInv_invol]
    subst this
    have hαo : ¬ M.IsOuter (M.edgeInv d) := fun ho =>
      hq.1 (by rw [← hd']; exact (isOuterFace_faceOf _).mpr ho)
    exact rightFaces_of_adj hno hdB hαB hαo (by rw [hd']; exact hq)

include hB hA hBp hg in
/-- The reachable faces lie left of `Lx ++ g` and right of `Lx ++ R`. -/
theorem region_sub_left {q : MapFace M} (hq : q ∈ RegionFacesC M true g R) :
    q ∈ LeftFaces M (Lx ++ g) ∩ RightFaces M (Lx ++ R) := by
  have hm := hB.noMissing
  obtain ⟨d, hdg, hdR, hno, hr⟩ := hq
  simp only [seedDart, ite_true] at hno hr
  have hno' : ¬ M.IsOuter d := fun h => hno ((isOuterFace_faceOf _).mpr h)
  have key : ∀ e : Fin N, ¬ M.IsOuter e → e ∉ g ++ R → M.edgeInv e ∉ g ++ R →
      faceOf M e ∈ LeftFaces M (Lx ++ g) → faceOf M e ∈ RightFaces M (Lx ++ R) →
      ¬ M.IsOuter (M.edgeInv e) → faceOf M (M.edgeInv e) ∈ LeftFaces M (Lx ++ g) ∩
        RightFaces M (Lx ++ R) := by
    intro e heo heW hαW hL hR hαo
    have hnLx : e ∉ Lx ∧ M.edgeInv e ∉ Lx := by
      constructor
      · intro h
        exact Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hBp)
          (mem_leftFaces_of_mem (List.mem_append_left _ h) heo) hR
      · intro h
        exact Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hA) hL
          (by have := mem_rightFaces_of_mem (List.mem_append_left g h) (by rw [M.edgeInv_invol]; exact heo)
              rwa [M.edgeInv_invol] at this)
    simp only [List.mem_append, not_or] at heW hαW
    have hA1 : e ∉ Lx ++ g := by simp [hnLx.1, heW.1]
    have hA2 : M.edgeInv e ∉ Lx ++ g := by simp [hnLx.2, hαW.1]
    have hB1 : e ∉ Lx ++ R := by simp [hnLx.1, heW.2]
    have hB2 : M.edgeInv e ∉ Lx ++ R := by simp [hnLx.2, hαW.2]
    constructor
    · exact leftFaces_of_adj hαo hA2 (by rw [M.edgeInv_invol]; exact hA1) (by rw [M.edgeInv_invol]; exact heo)
        (by rw [M.edgeInv_invol]; exact hL)
    · exact rightFaces_of_adj hαo hB2 (by rw [M.edgeInv_invol]; exact hB1) (by rw [M.edgeInv_invol]; exact heo)
        (by rw [M.edgeInv_invol]; exact hR)
  have hseed := seed_mem_left hB hA hBp hg hdg hdR hno'
  induction hr with
  | refl => exact hseed
  | @tail b c _ hstep ih =>
    obtain ⟨hbL, hbR⟩ := ih
    rcases hstep with ⟨e, rfl, rfl, hbo, hco, heW, hαW⟩ | ⟨e, rfl, rfl, hco, hbo, heW, hαW⟩
    · exact key e ((isOuterFace_faceOf _).not.mp hbo) heW hαW hbL hbR ((isOuterFace_faceOf _).not.mp hco)
    · have := key (M.edgeInv e) ((isOuterFace_faceOf _).not.mp hbo) hαW (by rw [M.edgeInv_invol]; exact heW)
        hbL hbR (by rw [M.edgeInv_invol]; exact (isOuterFace_faceOf _).not.mp hco)
      rwa [M.edgeInv_invol] at this

include hB hA hBp hg in
/-- **Strip connectivity, left version.** -/
theorem strip_connected_left {q : MapFace M} (hL : q ∈ LeftFaces M (Lx ++ g))
    (hR : q ∈ RightFaces M (Lx ++ R)) : q ∈ RegionFacesC M true g R := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hA
  obtain ⟨d0, rfl⟩ := Quotient.exists_rep q
  change faceOf M d0 ∈ _ at hL hR ⊢
  by_contra hnot
  refine lconn_core_left hB
    (fun y => ¬ M.IsOuter y ∧ faceOf M y ∈ LeftFaces M (Lx ++ g) ∧ faceOf M y ∈ RightFaces M (Lx ++ R) ∧
      faceOf M y ∉ RegionFacesC M true g R) ?_ (fun y hy => hy.1) ?_ d0
    ⟨fun ho => hL.1 ((isOuterFace_faceOf _).mpr ho), hL, hR, hnot⟩
  · intro y
    simp only [outer_faceSucc_iff, faceOf_faceSucc]
  · intro z hz ⟨⟨hzo, hzL, hzR, hzF⟩, hαX⟩
    have hnt : ¬ M.tail (M.edgeInv z) := (FaceShape.tail_edgeInv hm z).not.mpr (not_not.mpr hz)
    have hαA : M.edgeInv z ∉ Lx ++ g := fun h => hnt (tail_of_ssPath hA h)
    have hαB : M.edgeInv z ∉ Lx ++ R := fun h => hnt (tail_of_ssPath hBp h)
    have hzB : z ∉ Lx ++ R := fun h => Set.disjoint_left.mp
      (leftFaces_disjoint_rightFaces hB hBp) (mem_leftFaces_of_mem h hzo) hzR
    have hzA : z ∉ Lx ++ g := by
      intro h
      rcases List.mem_append.mp h with h1 | h1
      · exact hzB (List.mem_append_left _ h1)
      · by_cases hzRR : z ∈ R
        · exact hzB (List.mem_append_right _ hzRR)
        · exact hzF ⟨z, h1, hzRR, by simpa [seedDart] using (isOuterFace_faceOf z).not.mpr hzo,
            by simpa [seedDart] using Relation.ReflTransGen.refl⟩
    have hαo : ¬ M.IsOuter (M.edgeInv z) := by
      intro ho
      rcases outer_mem_arcs hm ho with hu | hl
      · exact hnt (ulDarts_tail hu)
      · have h1 := hs.2.1 _ (Or.inl hl)
        have h2 := hs.2.2.2 z (fun h => h.elim hzA hαA)
        have h3 := lset_subset hs (lset_of_mem_leftFaces hzL rfl)
        rw [← h2, h1] at h3
        exact absurd h3 (by decide)
    have hzW : z ∉ g ++ R := fun h => (List.mem_append.mp h).elim
      (fun h => hzA (List.mem_append_right _ h)) (fun h => hzB (List.mem_append_right _ h))
    have hαW : M.edgeInv z ∉ g ++ R := fun h => (List.mem_append.mp h).elim
      (fun h => hαA (List.mem_append_right _ h)) (fun h => hαB (List.mem_append_right _ h))
    refine hαX ⟨hαo, lf_swap hzA hαA hzL hαo, rf_swap hzB hαB hzR hαo, fun hF => hzF ?_⟩
    obtain ⟨d, hdg, hdR, hno, hr⟩ := hF
    exact ⟨d, hdg, hdR, hno, hr.tail (Or.inr ⟨z, rfl, rfl, (isOuterFace_faceOf _).not.mpr hzo,
      (isOuterFace_faceOf _).not.mpr hαo, hzW, hαW⟩)⟩

include hB hA hBp hg in
/-- **The finite region left of `Lx ++ g` and right of `Lx ++ R` as face reachability.** -/
theorem region_iff_left {d : Fin N} (hdLx : d ∉ Lx) (hαLx : M.edgeInv d ∉ Lx) :
    d ∈ BarrierRegion M (Lx ++ g) (Lx ++ R) true ↔
      d ∈ g ∨ M.edgeInv d ∈ g ∨ d ∈ R ∨ M.edgeInv d ∈ R ∨
        ∃ q ∈ RegionFacesC M true g R, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  have hgA : ∀ e ∈ Lx ++ g, e ∈ SideDarts M (Lx ++ R) false := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact hg e h
  have hRA : ∀ e ∈ Lx ++ R, e ∈ SideDarts M (Lx ++ g) true := by
    have := sym_sideDarts hB hBp hA false hgA
    simpa using this
  unfold BarrierRegion
  simp only [Set.mem_inter_iff]
  have hSD : ∀ {S : Set (MapFace M)} {e : Fin N},
      (∃ q ∈ S, ∃ d₁, faceOf M d₁ = q ∧ (e = d₁ ∨ e = M.edgeInv d₁)) ↔
        (faceOf M e ∈ S ∨ faceOf M (M.edgeInv e) ∈ S) := by
    intro S e
    constructor
    · rintro ⟨q, hq, d₁, rfl, rfl | rfl⟩
      · exact Or.inl hq
      · right; rw [M.edgeInv_invol]; exact hq
    · rintro (h | h)
      · exact ⟨_, h, e, rfl, Or.inl rfl⟩
      · exact ⟨_, h, M.edgeInv e, rfl, Or.inr (M.edgeInv_invol e).symm⟩
  constructor
  · rintro ⟨h1, h2⟩
    change d ∈ SideDarts M (Lx ++ R) false at h2
    rw [mem_sideDarts_true_iff] at h1
    rw [mem_sideDarts_false_iff] at h2
    by_cases hdA : d ∈ Lx ++ g
    · exact Or.inl ((List.mem_append.mp hdA).resolve_left hdLx)
    by_cases hαA : M.edgeInv d ∈ Lx ++ g
    · exact Or.inr (Or.inl ((List.mem_append.mp hαA).resolve_left hαLx))
    by_cases hdB : d ∈ Lx ++ R
    · exact Or.inr (Or.inr (Or.inl ((List.mem_append.mp hdB).resolve_left hdLx)))
    by_cases hαB : M.edgeInv d ∈ Lx ++ R
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((List.mem_append.mp hαB).resolve_left hαLx))))
    right; right; right; right
    have hS1 := hSD.mp ((h1.resolve_left hdA).resolve_left hαA)
    have hS2 := hSD.mp ((h2.resolve_left hdB).resolve_left hαB)
    have F : ∃ q, q ∈ LeftFaces M (Lx ++ g) ∧ q ∈ RightFaces M (Lx ++ R) ∧
        ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
      rcases hS1 with h1' | h1' <;> rcases hS2 with h2' | h2'
      · exact ⟨_, h1', h2', d, rfl, Or.inl rfl⟩
      · have ho : ¬ M.IsOuter (M.edgeInv d) := (isOuterFace_faceOf _).not.mp h2'.1
        exact ⟨_, lf_swap hdA hαA h1' ho, h2', M.edgeInv d, rfl, Or.inr (M.edgeInv_invol d).symm⟩
      · have ho : ¬ M.IsOuter d := (isOuterFace_faceOf _).not.mp h2'.1
        have := lf_swap (e := M.edgeInv d) hαA (by rw [M.edgeInv_invol]; exact hdA) h1'
          (by rw [M.edgeInv_invol]; exact ho)
        rw [M.edgeInv_invol] at this
        exact ⟨_, this, h2', d, rfl, Or.inl rfl⟩
      · exact ⟨_, h1', h2', M.edgeInv d, rfl, Or.inr (M.edgeInv_invol d).symm⟩
    obtain ⟨q, hq1, hq2, d', hd', hdd'⟩ := F
    exact ⟨q, strip_connected_left hB hA hBp hg hq1 hq2, d', hd', hdd'⟩
  · intro h
    have hgd : ∀ e ∈ g, e ∈ SideDarts M (Lx ++ g) true ∧ e ∈ SideDarts M (Lx ++ R) false := fun e he =>
      ⟨(mem_sideDarts_true_iff _ _).mpr (Or.inl (List.mem_append_right _ he)), hg e he⟩
    have hRd : ∀ e ∈ R, e ∈ SideDarts M (Lx ++ g) true ∧ e ∈ SideDarts M (Lx ++ R) false := fun e he =>
      ⟨hRA e (List.mem_append_right _ he),
        (mem_sideDarts_false_iff _ _).mpr (Or.inl (List.mem_append_right _ he))⟩
    have hbk : ∀ e, M.edgeInv e ∈ SideDarts M (Lx ++ g) true ∧ M.edgeInv e ∈ SideDarts M (Lx ++ R) false →
        e ∈ SideDarts M (Lx ++ g) true ∧ e ∈ SideDarts M (Lx ++ R) false := by
      intro e he
      have h1 := sideDarts_edgeInv true he.1
      have h2 := sideDarts_edgeInv false he.2
      rw [M.edgeInv_invol] at h1 h2
      exact ⟨h1, h2⟩
    rcases h with h | h | h | h | ⟨q, hq, d', hd', hdd⟩
    · exact hgd d h
    · exact hbk d (hgd _ h)
    · exact hRd d h
    · exact hbk d (hRd _ h)
    · obtain ⟨hq1, hq2⟩ := region_sub_left hB hA hBp hg hq
      exact ⟨(mem_sideDarts_true_iff _ _).mpr (Or.inr (Or.inr ⟨q, hq1, d', hd', hdd⟩)),
        (mem_sideDarts_false_iff _ _).mpr (Or.inr (Or.inr ⟨q, hq2, d', hd', hdd⟩))⟩

end StripLeft

end BipolarBusemann.Internal.Quadrant

end
