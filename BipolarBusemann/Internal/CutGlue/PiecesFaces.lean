module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesSide
public import BipolarBusemann.Internal.CutGlue.RestrictLemmas

/-!
# Counting faces of the cut pieces (packet CG5, part 2)

For a restriction `M'` of `M` to the closed side `SideDarts M P c`:

* the inner darts of colour `c` keep their `φ`-cycle (`restr_faceSucc_din`);
* `numFaces M = 1 + F_true + F_false`, where `F_c` is the number of `φ`-cycles of inner darts of
  colour `c` (`numFaces_eq`);
* `numFaces M' = F_c + c'` where `c'` is the number of `φ'`-cycles that contain no inner dart of
  colour `c` (`numFaces_restrict`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

/-- Inner darts of colour `c`. -/
def Din (M : DirectedMapWithMissing (Fin N)) (side : Fin N → Bool) (c : Bool) (d : Fin N) : Prop :=
  ¬ M.IsOuter d ∧ side d = c

theorem cycMeet_union {X : Type*} (σ : Equiv.Perm X) (T₁ T₂ : Set X) :
    cycMeet σ (T₁ ∪ T₂) = cycMeet σ T₁ ∪ cycMeet σ T₂ := by
  ext q
  simp only [cycMeet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem cycMeet_disjoint {X : Type*} (σ : Equiv.Perm X) (T₁ T₂ : Set X)
    (h : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ σ.SameCycle x y) : Disjoint (cycMeet σ T₁) (cycMeet σ T₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro q ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact h x hx y hy (((cyc_mk_eq_iff σ _ _).mp hxy).symm)

/-- The number of faces as a cardinality of a set of face classes. -/
theorem numFaces_eq_ncard (M : DirectedMapWithMissing (Fin N)) :
    M.toCombinatorialMap.numFaces = (Set.univ : Set (CombinatorialMap.FaceQuotient M.toCombinatorialMap)).ncard := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  unfold CombinatorialMap.numFaces
  convert rfl

namespace CutSetup

theorem din_cases' (M : DirectedMapWithMissing (Fin N)) (side : Fin N → Bool) (d : Fin N) :
    M.IsOuter d ∨ Din M side true d ∨ Din M side false d := by
  by_cases ho : M.IsOuter d
  · exact Or.inl ho
  · cases hd : side d
    · exact Or.inr (Or.inr ⟨ho, hd⟩)
    · exact Or.inr (Or.inl ⟨ho, hd⟩)

variable (h : CutSetup M P side s t)

include h

theorem din_faceSucc {c : Bool} {x : Fin N} (hx : Din M side c x) :
    Din M side c (M.toCombinatorialMap.faceSucc x) := by
  refine ⟨fun ho => hx.1 ((outer_faceSucc_iff x).mp ho), ?_⟩
  rw [h.col.2.2.1 x hx.1]; exact hx.2

theorem din_of_sameCycle {c : Bool} {x y : Fin N} (hx : Din M side c x)
    (hxy : M.toCombinatorialMap.faceSucc.SameCycle x y) : Din M side c y :=
  mem_of_sameCycle_inv M.toCombinatorialMap.faceSucc {d | Din M side c d}
    (fun z hz => h.din_faceSucc hz) hx hxy

theorem numFaces_eq :
    M.toCombinatorialMap.numFaces = 1 +
      (cycMeet M.toCombinatorialMap.faceSucc {d | Din M side true d}).ncard +
      (cycMeet M.toCombinatorialMap.faceSucc {d | Din M side false d}).ncard := by
  set φ := M.toCombinatorialMap.faceSucc with hφ
  set O : Set (Fin N) := {d | M.IsOuter d} with hO
  have huniv : (Set.univ : Set (CombinatorialMap.FaceQuotient M.toCombinatorialMap)) =
      cycMeet φ O ∪ cycMeet φ {d | Din M side true d} ∪ cycMeet φ {d | Din M side false d} := by
    rw [← cycMeet_union, ← cycMeet_union]
    ext q
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    simp only [Set.mem_univ, true_iff]
    refine ⟨d, ?_, rfl⟩
    rcases din_cases' M side d with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  have hOne : (cycMeet φ O).ncard = 1 := by
    have : cycMeet φ O = {Quotient.mk _ M.outer} := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (cyc_mk_eq_iff φ _ _).mpr hx.symm
      · intro hq
        rw [Set.mem_singleton_iff] at hq
        exact ⟨M.outer, Equiv.Perm.SameCycle.refl _ _, hq.symm⟩
    rw [this, Set.ncard_singleton]
  have d1 : Disjoint (cycMeet φ O) (cycMeet φ {d | Din M side true d}) := by
    refine cycMeet_disjoint φ _ _ fun x hx y hy hxy => hy.1 ?_
    exact (mem_of_sameCycle_inv φ O (fun z hz => (outer_faceSucc_iff z).mpr hz) hx hxy)
  have d2 : Disjoint (cycMeet φ O) (cycMeet φ {d | Din M side false d}) := by
    refine cycMeet_disjoint φ _ _ fun x hx y hy hxy => hy.1 ?_
    exact (mem_of_sameCycle_inv φ O (fun z hz => (outer_faceSucc_iff z).mpr hz) hx hxy)
  have d3 : Disjoint (cycMeet φ {d | Din M side true d}) (cycMeet φ {d | Din M side false d}) := by
    refine cycMeet_disjoint φ _ _ fun x hx y hy hxy => ?_
    have := (h.din_of_sameCycle hx hxy).2
    rw [hy.2] at this; exact absurd this (by decide)
  rw [numFaces_eq_ncard M, huniv, Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨d2, d3⟩)
    (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _), hOne]

section Restrict

variable {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}

/-- The darts of the restriction that are mapped to inner darts of colour `c`. -/
def Dp (M : DirectedMapWithMissing (Fin N)) (side : Fin N → Bool) (c : Bool) (ι : Fin N' ↪ Fin N) :
    Set (Fin N') :=
  {d | Din M side c (ι d)}

variable {c : Bool} (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c)

include hR hr

omit hR in
theorem din_mem_range {d : Fin N} (hd : Din M side c d) : d ∈ Set.range ι := by
  rw [hr, h.mem_sideDarts_iff]; exact Or.inl hd.2

theorem restr_faceSucc_din {d : Fin N'} (hd : Din M side c (ι d)) :
    ι (M'.toCombinatorialMap.faceSucc d) = M.toCombinatorialMap.faceSucc (ι d) :=
  restr_faceSucc hR d (h.din_mem_range hr (h.din_faceSucc hd))

theorem dp_invariant : ∀ x ∈ Dp M side c ι, M'.toCombinatorialMap.faceSucc x ∈ Dp M side c ι := by
  intro x hx
  change Din M side c (ι _)
  rw [h.restr_faceSucc_din hR hr hx]
  exact h.din_faceSucc hx

theorem numFaces_restrict :
    M'.toCombinatorialMap.numFaces =
      (cycMeet M.toCombinatorialMap.faceSucc {d | Din M side c d}).ncard +
        (cycMeet M'.toCombinatorialMap.faceSucc (Dp M side c ι))ᶜ.ncard := by
  rw [numFaces_eq_ncard M', Set.ncard_univ, ← Set.ncard_add_ncard_compl
    (cycMeet M'.toCombinatorialMap.faceSucc (Dp M side c ι))]
  congr 1
  refine (ncard_cycMeet_eq M'.toCombinatorialMap.faceSucc M.toCombinatorialMap.faceSucc ι ι.injective
    (Dp M side c ι) {d | Din M side c d} (h.dp_invariant hR hr) (fun x hx => ?_) ?_).symm.symm
  · exact h.restr_faceSucc_din hR hr hx
  · ext d
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hd
      obtain ⟨x, rfl⟩ := h.din_mem_range hr hd
      exact ⟨x, hd, rfl⟩

end Restrict

end CutSetup

end CutGlue

end BipolarBusemann

end
