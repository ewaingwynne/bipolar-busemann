module

public import BipolarBusemann.Internal.CutGlue.LConn

/-!
# Identification of the frozen sides with the arc closures (packet CG3, part 3)

For a bipolar map `M` and a simple source-sink dart path `P`:

* `leftFaces_eq`, `rightFaces_eq`: `LeftFaces M P` (resp. `RightFaces M P`) is the set of
  `faceOf d` for the internal darts `d` of `Lset M P` (resp. `Rset M P`);
* `sideDarts_true_eq`, `sideDarts_false_eq`: `SideDarts M P true = Lset ∪ α Lset`, and likewise
  for `false` with `Rset`;
* `sideDarts_union`: `S_L ∪ S_R` is everything; `sideDarts_inter`: `S_L ∩ S_R` is the seam
  `P ∪ α P`;
* `leftFaces_disjoint_rightFaces`: no face lies on both sides.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem mem_sideDarts_true_iff (P : List (Fin N)) (d : Fin N) :
    d ∈ SideDarts M P true ↔ d ∈ P ∨ M.edgeInv d ∈ P ∨
      ∃ q ∈ LeftFaces M P, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  simp [SideDarts]

theorem mem_sideDarts_false_iff (P : List (Fin N)) (d : Fin N) :
    d ∈ SideDarts M P false ↔ d ∈ P ∨ M.edgeInv d ∈ P ∨
      ∃ q ∈ RightFaces M P, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  simp [SideDarts]

theorem orbit_closed (Y : Set (Fin N)) (hY : ∀ z ∈ Y, ¬ M.IsOuter z → M.toCombinatorialMap.faceSucc z ∈ Y)
    {x y : Fin N} (hx : x ∈ Y) (hxo : ¬ M.IsOuter x)
    (hxy : M.toCombinatorialMap.faceSucc.SameCycle x y) : y ∈ Y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  have : ∀ k : ℕ, ((M.toCombinatorialMap.faceSucc ^ k) x) ∈ Y ∧
      ¬ M.IsOuter ((M.toCombinatorialMap.faceSucc ^ k) x) := by
    intro k
    induction k with
    | zero => simpa using ⟨hx, hxo⟩
    | succ k ih =>
      rw [pow_succ']
      exact ⟨hY _ ih.1 ih.2, fun h => ih.2 ((outer_faceSucc_iff _).mp h)⟩
  exact (this k).1

theorem lset_orbit {P : List (Fin N)} {x y : Fin N} (hx : x ∈ Lset M P) (hxo : ¬ M.IsOuter x)
    (hxy : M.toCombinatorialMap.faceSucc.SameCycle x y) : y ∈ Lset M P :=
  orbit_closed (Lset M P) (fun z ⟨a, ha, hr⟩ hzo => ⟨a, ha, hr.tail (Or.inl ⟨rfl, Or.inl hzo⟩)⟩)
    hx hxo hxy

theorem rset_orbit {P : List (Fin N)} {x y : Fin N} (hx : x ∈ Rset M P) (hxo : ¬ M.IsOuter x)
    (hxy : M.toCombinatorialMap.faceSucc.SameCycle x y) : y ∈ Rset M P :=
  orbit_closed (Rset M P) (fun z ⟨a, ha, hr⟩ hzo => ⟨a, ha, hr.tail (Or.inl ⟨rfl, Or.inl hzo⟩)⟩)
    hx hxo hxy

theorem mem_lset_of_seam {P : List (Fin N)} {x : Fin N} (hx : x ∈ P) : x ∈ Lset M P :=
  ⟨x, Or.inr hx, Relation.ReflTransGen.refl⟩

theorem mem_rset_of_seam {P : List (Fin N)} {x : Fin N} (hx : M.edgeInv x ∈ P) :
    x ∈ Rset M P :=
  ⟨x, Or.inr ⟨M.edgeInv x, hx, by rw [M.edgeInv_invol]⟩, Relation.ReflTransGen.refl⟩

theorem lset_of_reach {P : List (Fin N)} {p : Fin N} (hp : p ∈ P) {q : MapFace M}
    (hr : Relation.ReflTransGen (FaceAdj M P) (faceOf M p) q) :
    ¬ IsOuterFace M q → ∀ d, faceOf M d = q → d ∈ Lset M P := by
  induction hr with
  | refl =>
    intro hqo d hd
    exact lset_orbit (mem_lset_of_seam hp) (fun h => hqo ((isOuterFace_faceOf p).mpr h))
      ((faceOf_eq_iff _ _).mp hd.symm)
  | @tail b c _ hstep ih =>
    intro hqo d hd
    obtain ⟨e, he1, he2, hb, hc, heP, hαeP⟩ := hstep
    have heL := ih hb e he1
    have heo : ¬ M.IsOuter e := fun h => hb (he1 ▸ (isOuterFace_faceOf e).mpr h)
    have hαo : ¬ M.IsOuter (M.edgeInv e) := fun h => hc (he2 ▸ (isOuterFace_faceOf _).mpr h)
    obtain ⟨a, ha, hra⟩ := heL
    have hαL : M.edgeInv e ∈ Lset M P :=
      ⟨a, ha, hra.tail (Or.inr ⟨rfl, by tauto⟩)⟩
    exact lset_orbit hαL hαo ((faceOf_eq_iff _ _).mp (he2.trans hd.symm))

theorem rset_of_reach {P : List (Fin N)} {p : Fin N} (hp : p ∈ P) {q : MapFace M}
    (hr : Relation.ReflTransGen (FaceAdj M P) (faceOf M (M.edgeInv p)) q) :
    ¬ IsOuterFace M q → ∀ d, faceOf M d = q → d ∈ Rset M P := by
  induction hr with
  | refl =>
    intro hqo d hd
    exact rset_orbit (mem_rset_of_seam (by rw [M.edgeInv_invol]; exact hp))
      (fun h => hqo ((isOuterFace_faceOf _).mpr h)) ((faceOf_eq_iff _ _).mp hd.symm)
  | @tail b c _ hstep ih =>
    intro hqo d hd
    obtain ⟨e, he1, he2, hb, hc, heP, hαeP⟩ := hstep
    have heL := ih hb e he1
    have hαo : ¬ M.IsOuter (M.edgeInv e) := fun h => hc (he2 ▸ (isOuterFace_faceOf _).mpr h)
    obtain ⟨a, ha, hra⟩ := heL
    have hαL : M.edgeInv e ∈ Rset M P :=
      ⟨a, ha, hra.tail (Or.inr ⟨rfl, by tauto⟩)⟩
    exact rset_orbit hαL hαo ((faceOf_eq_iff _ _).mp (he2.trans hd.symm))

theorem lset_of_mem_leftFaces {P : List (Fin N)} {q : MapFace M} (hq : q ∈ LeftFaces M P)
    {d : Fin N} (hd : faceOf M d = q) : d ∈ Lset M P := by
  obtain ⟨hqo, p, hp, hr⟩ := hq
  exact lset_of_reach hp hr hqo d hd

theorem rset_of_mem_rightFaces {P : List (Fin N)} {q : MapFace M} (hq : q ∈ RightFaces M P)
    {d : Fin N} (hd : faceOf M d = q) : d ∈ Rset M P := by
  obtain ⟨hqo, p, hp, hr⟩ := hq
  exact rset_of_reach hp hr hqo d hd

/-- `LeftFaces` is the set of faces of the internal darts of `Lset`. -/
theorem leftFaces_eq (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    LeftFaces M P = (fun d => faceOf M d) '' {d | d ∈ Lset M P ∧ ¬ M.IsOuter d} := by
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  ext q
  constructor
  · intro hq
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    have hd : faceOf M d = Quotient.mk _ d := rfl
    refine ⟨d, ⟨lset_of_mem_leftFaces hq rfl, fun h => hq.1 ((isOuterFace_faceOf d).mpr h)⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hdo⟩, rfl⟩
    exact lconn_left hB hP hs hdo (lset_subset hs hd)

/-- `RightFaces` is the set of faces of the internal darts of `Rset`. -/
theorem rightFaces_eq (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    RightFaces M P = (fun d => faceOf M d) '' {d | d ∈ Rset M P ∧ ¬ M.IsOuter d} := by
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  ext q
  constructor
  · intro hq
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    refine ⟨d, ⟨rset_of_mem_rightFaces hq rfl, fun h => hq.1 ((isOuterFace_faceOf d).mpr h)⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hdo⟩, rfl⟩
    exact lconn_right hB hP hs hdo (rset_subset hs hd)

theorem leftFaces_disjoint_rightFaces (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    Disjoint (LeftFaces M P) (RightFaces M P) := by
  refine Set.disjoint_left.mpr fun q hl hr => ?_
  obtain ⟨d, rfl⟩ := Quotient.exists_rep q
  exact Set.disjoint_left.mp (lset_inter_rset hB hP) (lset_of_mem_leftFaces hl rfl)
    (rset_of_mem_rightFaces hr rfl)

theorem lset_mem_side (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {x : Fin N}
    (hx : x ∈ Lset M P) : x ∈ SideDarts M P true ∧ M.edgeInv x ∈ SideDarts M P true := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  obtain ⟨s, t, -, -, hPt, -⟩ := id hP
  have hPtail : ∀ p ∈ P, M.tail p := fun p hp => (hPt.1.1 p hp).2
  have hxs := lset_subset hs hx
  rw [mem_sideDarts_true_iff, mem_sideDarts_true_iff]
  by_cases hxo : M.IsOuter x
  · by_cases hseam : x ∈ P ∨ M.edgeInv x ∈ P
    · rcases hseam with h | h
      · exact ⟨Or.inl h, Or.inr (Or.inl (by rw [M.edgeInv_invol]; exact h))⟩
      · exact ⟨Or.inr (Or.inl h), Or.inl h⟩
    · have hside : side (M.edgeInv x) = true := by rw [hs.2.2.2 x hseam]; exact hxs
      have hxt : M.tail x := by
        rcases outer_mem_arcs hm hxo with hu | hl
        · exact ulDarts_tail hu
        · have := hs.2.1 _ (Or.inl hl); rw [hxs] at this; exact absurd this (by decide)
      have hao : ¬ M.IsOuter (M.edgeInv x) := by
        intro hao
        rcases outer_mem_arcs hm hao with hu | hl
        · have := ulDarts_tail hu
          have h3 := FaceShape.tail_edgeInv hm x
          tauto
        · have := hs.2.1 _ (Or.inl hl); rw [hside] at this; exact absurd this (by decide)
      have hF := lconn_left hB hP hs hao hside
      exact ⟨Or.inr (Or.inr ⟨_, hF, M.edgeInv x, rfl, Or.inr (M.edgeInv_invol x).symm⟩),
        Or.inr (Or.inr ⟨_, hF, M.edgeInv x, rfl, Or.inl rfl⟩)⟩
  · have hF := lconn_left hB hP hs hxo hxs
    exact ⟨Or.inr (Or.inr ⟨_, hF, x, rfl, Or.inl rfl⟩),
      Or.inr (Or.inr ⟨_, hF, x, rfl, Or.inr rfl⟩)⟩

theorem rset_mem_side (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {x : Fin N}
    (hx : x ∈ Rset M P) : x ∈ SideDarts M P false ∧ M.edgeInv x ∈ SideDarts M P false := by
  have hm := hB.noMissing
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  have hxs := rset_subset hs hx
  rw [mem_sideDarts_false_iff, mem_sideDarts_false_iff]
  by_cases hxo : M.IsOuter x
  · by_cases hseam : x ∈ P ∨ M.edgeInv x ∈ P
    · rcases hseam with h | h
      · exact ⟨Or.inl h, Or.inr (Or.inl (by rw [M.edgeInv_invol]; exact h))⟩
      · exact ⟨Or.inr (Or.inl h), Or.inl h⟩
    · have hside : side (M.edgeInv x) = false := by rw [hs.2.2.2 x hseam]; exact hxs
      have hxt : ¬ M.tail x := by
        rcases outer_mem_arcs hm hxo with hu | hl
        · have := hs.1 _ (Or.inl hu); rw [hxs] at this; exact absurd this (by decide)
        · exact hl.2.1
      have hao : ¬ M.IsOuter (M.edgeInv x) := by
        intro hao
        rcases outer_mem_arcs hm hao with hu | hl
        · have := hs.1 _ (Or.inl hu); rw [hside] at this; exact absurd this (by decide)
        · have := hl.2.1
          have h3 := FaceShape.tail_edgeInv hm x
          tauto
      have hF := lconn_right hB hP hs hao hside
      exact ⟨Or.inr (Or.inr ⟨_, hF, M.edgeInv x, rfl, Or.inr (M.edgeInv_invol x).symm⟩),
        Or.inr (Or.inr ⟨_, hF, M.edgeInv x, rfl, Or.inl rfl⟩)⟩
  · have hF := lconn_right hB hP hs hxo hxs
    exact ⟨Or.inr (Or.inr ⟨_, hF, x, rfl, Or.inl rfl⟩),
      Or.inr (Or.inr ⟨_, hF, x, rfl, Or.inr rfl⟩)⟩

/-- `SideDarts M P true = Lset ∪ α Lset`. -/
theorem sideDarts_true_eq (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    SideDarts M P true = {d | d ∈ Lset M P ∨ M.edgeInv d ∈ Lset M P} := by
  ext d
  constructor
  · intro hd
    rw [mem_sideDarts_true_iff] at hd
    rcases hd with h | h | ⟨q, hq, d', hd', hd | hd⟩
    · exact Or.inl (mem_lset_of_seam h)
    · exact Or.inr (mem_lset_of_seam h)
    · exact Or.inl (hd ▸ lset_of_mem_leftFaces hq hd')
    · exact Or.inr (by rw [hd, M.edgeInv_invol]; exact lset_of_mem_leftFaces hq hd')
  · rintro (h | h)
    · exact (lset_mem_side hB hP h).1
    · have := (lset_mem_side hB hP h).2
      rwa [M.edgeInv_invol] at this

/-- `SideDarts M P false = Rset ∪ α Rset`. -/
theorem sideDarts_false_eq (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    SideDarts M P false = {d | d ∈ Rset M P ∨ M.edgeInv d ∈ Rset M P} := by
  ext d
  constructor
  · intro hd
    rw [mem_sideDarts_false_iff] at hd
    rcases hd with h | h | ⟨q, hq, d', hd', hd | hd⟩
    · exact Or.inr (by
        have := mem_rset_of_seam (M := M) (x := M.edgeInv d) (by rw [M.edgeInv_invol]; exact h)
        exact this)
    · exact Or.inl (mem_rset_of_seam h)
    · exact Or.inl (hd ▸ rset_of_mem_rightFaces hq hd')
    · exact Or.inr (by rw [hd, M.edgeInv_invol]; exact rset_of_mem_rightFaces hq hd')
  · rintro (h | h)
    · exact (rset_mem_side hB hP h).1
    · have := (rset_mem_side hB hP h).2
      rwa [M.edgeInv_invol] at this

theorem sideDarts_union (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    SideDarts M P true ∪ SideDarts M P false = Set.univ := by
  rw [sideDarts_true_eq hB hP, sideDarts_false_eq hB hP]
  refine Set.eq_univ_of_forall fun d => ?_
  rcases lset_rset_cover hB hP d with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

theorem sideDarts_inter (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    SideDarts M P true ∩ SideDarts M P false = {d | d ∈ P ∨ M.edgeInv d ∈ P} := by
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  rw [sideDarts_true_eq hB hP, sideDarts_false_eq hB hP]
  ext d
  constructor
  · rintro ⟨hl, hr⟩
    by_contra hseam
    have hα := hs.2.2.2 d hseam
    have ht : side d = true := by
      rcases hl with h | h
      · exact lset_subset hs h
      · rw [← hα]; exact lset_subset hs h
    have hf : side d = false := by
      rcases hr with h | h
      · exact rset_subset hs h
      · rw [← hα]; exact rset_subset hs h
    rw [ht] at hf; exact absurd hf (by decide)
  · rintro (h | h)
    · exact ⟨Or.inl (mem_lset_of_seam h), Or.inr (mem_rset_of_seam (x := M.edgeInv d) (by rw [M.edgeInv_invol]; exact h))⟩
    · exact ⟨Or.inr (by exact mem_lset_of_seam h), Or.inl (mem_rset_of_seam h)⟩

end CutGlue

end BipolarBusemann

end
