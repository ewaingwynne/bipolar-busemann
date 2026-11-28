module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodExtSide
public import BipolarBusemann.Internal.Quadrant.FinGeodSym
public import BipolarBusemann.Internal.CutGlue.SideSets
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# The finite region between a geodesic and the barrier, as a face-reachability set (packet G4b, part 1)

For a bipolar map `M`, dart lists `Lx`, `g`, `R` with `Lx ++ g` and `Lx ++ R` simple source-sink paths and
`g` in the closed left side of `Lx ++ R`, the faces of `M` that lie right of `Lx ++ g` and left of `Lx ++ R`
(G3's `BarrierRegion`) are exactly the faces `RegionFaces M g R` reachable by dual adjacency from the right
faces of the darts of `g` that are not darts of `R`, never crossing a dart of `g ∪ R` and never entering
the external face (the finite shape of the frozen `BetweenFacesHalf`).  `region_iff` is the translation
of `BarrierRegion` to this form, away from `Lx`.  The hard direction (`strip_connected`) is an application
of `lconn_core_right`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- Symmetric dual adjacency of non-external faces, across darts outside `W`. -/
def RegionAdj (M : DirectedMapWithMissing (Fin N)) (W : List (Fin N)) (q q' : MapFace M) : Prop :=
  FaceAdj M W q q' ∨ FaceAdj M W q' q

/-- The faces reachable from the right faces of the darts of `g` that are not in `R`, avoiding `g ∪ R`. -/
def RegionFaces (M : DirectedMapWithMissing (Fin N)) (g R : List (Fin N)) : Set (MapFace M) :=
  {q | ∃ d ∈ g, d ∉ R ∧ ¬ IsOuterFace M (faceOf M (M.edgeInv d)) ∧
    Relation.ReflTransGen (RegionAdj M (g ++ R)) (faceOf M (M.edgeInv d)) q}

/-- The seed dart of the face on the side `c` of a dart: the dart itself for the left side (`c = true`),
its reverse for the right side. -/
def seedDart (M : DirectedMapWithMissing (Fin N)) (c : Bool) (d : Fin N) : Fin N :=
  if c then d else M.edgeInv d

/-- The faces reachable from the faces on side `c` of the darts of `g` that are not in `R`. -/
def RegionFacesC (M : DirectedMapWithMissing (Fin N)) (c : Bool) (g R : List (Fin N)) :
    Set (MapFace M) :=
  {q | ∃ d ∈ g, d ∉ R ∧ ¬ IsOuterFace M (faceOf M (seedDart M c d)) ∧
    Relation.ReflTransGen (RegionAdj M (g ++ R)) (faceOf M (seedDart M c d)) q}

theorem regionFacesC_not_outer {c : Bool} {g R : List (Fin N)} {q : MapFace M}
    (hq : q ∈ RegionFacesC M c g R) : ¬ IsOuterFace M q := by
  obtain ⟨d, -, -, hno, hr⟩ := hq
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hstep⟩
  · exact hno
  · rcases hstep with ⟨e, -, -, -, h, -⟩ | ⟨e, -, -, h, -, -⟩
    · exact h
    · exact h

theorem regionFacesC_false : RegionFacesC M false = RegionFaces M := by
  funext g R
  rfl

theorem sideDarts_edgeInv (c : Bool) {P : List (Fin N)} {d : Fin N} (h : d ∈ SideDarts M P c) :
    M.edgeInv d ∈ SideDarts M P c := by
  unfold SideDarts at *
  simp only [Set.mem_setOf_eq] at *
  rcases h with h | h | ⟨q, hq, d', hd', hd⟩
  · exact Or.inr (Or.inl (by rw [M.edgeInv_invol]; exact h))
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨q, hq, d', hd', ?_⟩)
    rcases hd with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (M.edgeInv_invol _)

theorem rf_swap {P : List (Fin N)} {e : Fin N} (he : e ∉ P) (hαe : M.edgeInv e ∉ P)
    (h : faceOf M e ∈ RightFaces M P) (hα : ¬ M.IsOuter (M.edgeInv e)) :
    faceOf M (M.edgeInv e) ∈ RightFaces M P :=
  rightFaces_of_adj hα hαe (by rw [M.edgeInv_invol]; exact he)
    (by rw [M.edgeInv_invol]; exact (isOuterFace_faceOf _).not.mp h.1)
    (by rw [M.edgeInv_invol]; exact h)

theorem lf_swap {P : List (Fin N)} {e : Fin N} (he : e ∉ P) (hαe : M.edgeInv e ∉ P)
    (h : faceOf M e ∈ LeftFaces M P) (hα : ¬ M.IsOuter (M.edgeInv e)) :
    faceOf M (M.edgeInv e) ∈ LeftFaces M P :=
  leftFaces_of_adj hα hαe (by rw [M.edgeInv_invol]; exact he)
    (by rw [M.edgeInv_invol]; exact (isOuterFace_faceOf _).not.mp h.1)
    (by rw [M.edgeInv_invol]; exact h)

section Strip

variable (hB : IsBipolar M) {Lx g R : List (Fin N)} (hA : IsSSPath M (Lx ++ g))
  (hBp : IsSSPath M (Lx ++ R)) (hg : ∀ d ∈ g, d ∈ SideDarts M (Lx ++ R) true)

theorem tail_of_ssPath {P : List (Fin N)} (hP : IsSSPath M P) {d : Fin N} (hd : d ∈ P) : M.tail d := by
  obtain ⟨s, t, -, -, hPt, -⟩ := hP
  exact (hPt.1.1 d hd).2

include hB hA hBp hg in
theorem seed_mem {d : Fin N} (hdg : d ∈ g) (hdR : d ∉ R) (hno : ¬ M.IsOuter (M.edgeInv d)) :
    faceOf M (M.edgeInv d) ∈ RightFaces M (Lx ++ g) ∩ LeftFaces M (Lx ++ R) := by
  have hm := hB.noMissing
  refine ⟨mem_rightFaces_of_mem (List.mem_append_right _ hdg) hno, ?_⟩
  have hdLx : d ∉ Lx := by
    intro h
    have := IsSimplePath.nodup hA.choose_spec.choose_spec.2.2.2
    exact (List.nodup_append.mp this).2.2 d h d hdg rfl
  have hdB : d ∉ Lx ++ R := by simp [hdLx, hdR]
  have htd : M.tail d := tail_of_ssPath hA (List.mem_append_right _ hdg)
  have hnt : ¬ M.tail (M.edgeInv d) := (FaceShape.tail_edgeInv hm d).not.mpr (not_not.mpr htd)
  have hαB : M.edgeInv d ∉ Lx ++ R := fun h => hnt (tail_of_ssPath hBp h)
  have hs := hg d hdg
  rw [mem_sideDarts_true_iff] at hs
  rcases hs with h | h | ⟨q, hq, d', hd', hd | hd⟩
  · exact absurd h hdB
  · exact absurd h hαB
  · subst hd; subst hd'
    have hdo : ¬ M.IsOuter d := fun ho => hq.1 ((isOuterFace_faceOf _).mpr ho)
    exact leftFaces_of_adj hno hαB (by rw [M.edgeInv_invol]; exact hdB)
      (by rw [M.edgeInv_invol]; exact hdo)
      (by rw [M.edgeInv_invol]; exact hq)
  · have : d' = M.edgeInv d := by rw [hd, M.edgeInv_invol]
    subst this; rw [hd']; exact hq

include hB hA hBp hg in
/-- The reachable faces lie right of `Lx ++ g` and left of `Lx ++ R`. -/
theorem region_sub {q : MapFace M} (hq : q ∈ RegionFaces M g R) :
    q ∈ RightFaces M (Lx ++ g) ∩ LeftFaces M (Lx ++ R) := by
  have hm := hB.noMissing
  obtain ⟨d, hdg, hdR, hno, hr⟩ := hq
  have hno' : ¬ M.IsOuter (M.edgeInv d) := fun h => hno ((isOuterFace_faceOf _).mpr h)
  have key : ∀ e : Fin N, ¬ M.IsOuter e → e ∉ g ++ R → M.edgeInv e ∉ g ++ R →
      faceOf M e ∈ RightFaces M (Lx ++ g) → faceOf M e ∈ LeftFaces M (Lx ++ R) →
      ¬ M.IsOuter (M.edgeInv e) → faceOf M (M.edgeInv e) ∈ RightFaces M (Lx ++ g) ∩
        LeftFaces M (Lx ++ R) := by
    intro e heo heW hαW hR hL hαo
    have hnLx : e ∉ Lx ∧ M.edgeInv e ∉ Lx := by
      constructor
      · intro h
        exact Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hA)
          (mem_leftFaces_of_mem (List.mem_append_left _ h) heo) hR
      · intro h
        exact Set.disjoint_left.mp (leftFaces_disjoint_rightFaces hB hBp) hL
          (by have := mem_rightFaces_of_mem (List.mem_append_left R h) (by rw [M.edgeInv_invol]; exact heo)
              rwa [M.edgeInv_invol] at this)
    simp only [List.mem_append, not_or] at heW hαW
    have hA1 : e ∉ Lx ++ g := by simp [hnLx.1, heW.1]
    have hA2 : M.edgeInv e ∉ Lx ++ g := by simp [hnLx.2, hαW.1]
    have hB1 : e ∉ Lx ++ R := by simp [hnLx.1, heW.2]
    have hB2 : M.edgeInv e ∉ Lx ++ R := by simp [hnLx.2, hαW.2]
    constructor
    · exact rightFaces_of_adj hαo hA2 (by rw [M.edgeInv_invol]; exact hA1) (by rw [M.edgeInv_invol]; exact heo)
        (by rw [M.edgeInv_invol]; exact hR)
    · exact leftFaces_of_adj hαo hB2 (by rw [M.edgeInv_invol]; exact hB1) (by rw [M.edgeInv_invol]; exact heo)
        (by rw [M.edgeInv_invol]; exact hL)
  have hseed := seed_mem hB hA hBp hg hdg hdR hno'
  induction hr with
  | refl => exact hseed
  | @tail b c _ hstep ih =>
    obtain ⟨hbR, hbL⟩ := ih
    rcases hstep with ⟨e, rfl, rfl, hbo, hco, heW, hαW⟩ | ⟨e, rfl, rfl, hco, hbo, heW, hαW⟩
    · have := key e ((isOuterFace_faceOf _).not.mp hbo) heW hαW hbR hbL ((isOuterFace_faceOf _).not.mp hco)
      exact this
    · have := key (M.edgeInv e) ((isOuterFace_faceOf _).not.mp hbo) hαW (by rw [M.edgeInv_invol]; exact heW)
        hbR hbL (by rw [M.edgeInv_invol]; exact (isOuterFace_faceOf _).not.mp hco)
      rwa [M.edgeInv_invol] at this

include hB hA hBp hg in
/-- **Strip connectivity.**  Every face right of `Lx ++ g` and left of `Lx ++ R` is reachable from a seed
right of a dart of `g` outside `R`, avoiding `g ∪ R`. -/
theorem strip_connected {q : MapFace M} (hR : q ∈ RightFaces M (Lx ++ g))
    (hL : q ∈ LeftFaces M (Lx ++ R)) : q ∈ RegionFaces M g R := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hA
  obtain ⟨d0, rfl⟩ := Quotient.exists_rep q
  change faceOf M d0 ∈ _ at hR hL ⊢
  by_contra hnot
  refine lconn_core_right hB
    (fun y => ¬ M.IsOuter y ∧ faceOf M y ∈ RightFaces M (Lx ++ g) ∧ faceOf M y ∈ LeftFaces M (Lx ++ R) ∧
      faceOf M y ∉ RegionFaces M g R) ?_ (fun y hy => hy.1) ?_ d0
    ⟨fun ho => hR.1 ((isOuterFace_faceOf _).mpr ho), hR, hL, hnot⟩
  · intro y
    simp only [outer_faceSucc_iff, faceOf_faceSucc]
  · intro z hz ⟨hnz, ⟨hαo, hαR, hαL, hαF⟩⟩
    have hnt : ¬ M.tail (M.edgeInv z) := (FaceShape.tail_edgeInv hm z).not.mpr (not_not.mpr hz)
    have hαA : M.edgeInv z ∉ Lx ++ g := fun h => hnt (tail_of_ssPath hA h)
    have hαB : M.edgeInv z ∉ Lx ++ R := fun h => hnt (tail_of_ssPath hBp h)
    have hzB : z ∉ Lx ++ R := fun h => Set.disjoint_left.mp
      (leftFaces_disjoint_rightFaces hB hBp) hαL (mem_rightFaces_of_mem h hαo)
    have hzA : z ∉ Lx ++ g := by
      intro h
      rcases List.mem_append.mp h with h1 | h1
      · exact hzB (List.mem_append_left _ h1)
      · by_cases hzR : z ∈ R
        · exact hzB (List.mem_append_right _ hzR)
        · exact hαF ⟨z, h1, hzR, (isOuterFace_faceOf _).not.mpr hαo, Relation.ReflTransGen.refl⟩
    have hzo : ¬ M.IsOuter z := by
      intro ho
      rcases outer_mem_arcs hm ho with hu | hl
      · have h1 := hs.1 z (Or.inl hu)
        have h2 := hs.2.2.2 z (fun h => h.elim hzA hαA)
        have h3 := rset_subset hs (rset_of_mem_rightFaces hαR rfl)
        rw [h2, h1] at h3
        exact absurd h3 (by decide)
      · exact hl.2.1 hz
    have hzW : z ∉ g ++ R := fun h => (List.mem_append.mp h).elim
      (fun h => hzA (List.mem_append_right _ h)) (fun h => hzB (List.mem_append_right _ h))
    have hαW : M.edgeInv z ∉ g ++ R := fun h => (List.mem_append.mp h).elim
      (fun h => hαA (List.mem_append_right _ h)) (fun h => hαB (List.mem_append_right _ h))
    apply hnz
    refine ⟨hzo, rightFaces_of_adj hzo hzA hαA hαo hαR, leftFaces_of_adj hzo hzB hαB hαo hαL,
      fun hF => hαF ?_⟩
    obtain ⟨d, hdg, hdR, hno, hr⟩ := hF
    exact ⟨d, hdg, hdR, hno, hr.tail (Or.inl ⟨z, rfl, rfl, (isOuterFace_faceOf _).not.mpr hzo,
      (isOuterFace_faceOf _).not.mpr hαo, hzW, hαW⟩)⟩

include hB hA hBp hg in
/-- **The finite region as face reachability.**  Away from `Lx`, a dart lies in G3's region right of
`Lx ++ g` and left of `Lx ++ R` iff its edge belongs to `g`, to `R`, or to a face reachable from the
seeds. -/
theorem region_iff {d : Fin N} (hdLx : d ∉ Lx) (hαLx : M.edgeInv d ∉ Lx) :
    d ∈ BarrierRegion M (Lx ++ g) (Lx ++ R) false ↔
      d ∈ g ∨ M.edgeInv d ∈ g ∨ d ∈ R ∨ M.edgeInv d ∈ R ∨
        ∃ q ∈ RegionFaces M g R, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  have hm := hB.noMissing
  have hgA : ∀ e ∈ Lx ++ g, e ∈ SideDarts M (Lx ++ R) true := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact hg e h
  have hRA : ∀ e ∈ Lx ++ R, e ∈ SideDarts M (Lx ++ g) false := by
    have := sym_sideDarts hB hBp hA true hgA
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
    change d ∈ SideDarts M (Lx ++ R) true at h2
    rw [mem_sideDarts_false_iff] at h1
    rw [mem_sideDarts_true_iff] at h2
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
    have F : ∃ q, q ∈ RightFaces M (Lx ++ g) ∧ q ∈ LeftFaces M (Lx ++ R) ∧
        ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
      rcases hS1 with h1' | h1' <;> rcases hS2 with h2' | h2'
      · exact ⟨_, h1', h2', d, rfl, Or.inl rfl⟩
      · have ho : ¬ M.IsOuter (M.edgeInv d) := (isOuterFace_faceOf _).not.mp h2'.1
        exact ⟨_, rf_swap hdA hαA h1' ho, h2', M.edgeInv d, rfl, Or.inr (M.edgeInv_invol d).symm⟩
      · have ho : ¬ M.IsOuter d := (isOuterFace_faceOf _).not.mp h2'.1
        have := rf_swap (e := M.edgeInv d) hαA (by rw [M.edgeInv_invol]; exact hdA) h1'
          (by rw [M.edgeInv_invol]; exact ho)
        rw [M.edgeInv_invol] at this
        exact ⟨_, this, h2', d, rfl, Or.inl rfl⟩
      · exact ⟨_, h1', h2', M.edgeInv d, rfl, Or.inr (M.edgeInv_invol d).symm⟩
    obtain ⟨q, hq1, hq2, d', hd', hdd'⟩ := F
    exact ⟨q, strip_connected hB hA hBp hg hq1 hq2, d', hd', hdd'⟩
  · intro h
    have hgd : ∀ e ∈ g, e ∈ SideDarts M (Lx ++ g) false ∧ e ∈ SideDarts M (Lx ++ R) true := fun e he =>
      ⟨(mem_sideDarts_false_iff _ _).mpr (Or.inl (List.mem_append_right _ he)), hg e he⟩
    have hgα : ∀ e ∈ g, M.edgeInv e ∈ SideDarts M (Lx ++ g) false ∧
        M.edgeInv e ∈ SideDarts M (Lx ++ R) true := fun e he =>
      ⟨sideDarts_edgeInv _ (hgd e he).1, sideDarts_edgeInv _ (hgd e he).2⟩
    have hRd : ∀ e ∈ R, e ∈ SideDarts M (Lx ++ g) false ∧ e ∈ SideDarts M (Lx ++ R) true := fun e he =>
      ⟨hRA e (List.mem_append_right _ he),
        (mem_sideDarts_true_iff _ _).mpr (Or.inl (List.mem_append_right _ he))⟩
    have hbk : ∀ e, M.edgeInv e ∈ SideDarts M (Lx ++ g) false ∧ M.edgeInv e ∈ SideDarts M (Lx ++ R) true →
        e ∈ SideDarts M (Lx ++ g) false ∧ e ∈ SideDarts M (Lx ++ R) true := by
      intro e he
      have h1 := sideDarts_edgeInv false he.1
      have h2 := sideDarts_edgeInv true he.2
      rw [M.edgeInv_invol] at h1 h2
      exact ⟨h1, h2⟩
    rcases h with h | h | h | h | ⟨q, hq, d', hd', hdd⟩
    · exact hgd d h
    · exact hbk d (hgd _ h)
    · exact hRd d h
    · exact hbk d (hRd _ h)
    · obtain ⟨hq1, hq2⟩ := region_sub hB hA hBp hg hq
      exact ⟨(mem_sideDarts_false_iff _ _).mpr (Or.inr (Or.inr ⟨q, hq1, d', hd', hdd⟩)),
        (mem_sideDarts_true_iff _ _).mpr (Or.inr (Or.inr ⟨q, hq2, d', hd', hdd⟩))⟩

end Strip

end BipolarBusemann.Internal.Quadrant

end
