/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicBasic
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen

/-!
# Non-vacuity for packets CG0 and CG1: the one-edge map

`DirectedDistances.PlanarMap.singleEdgeDirected` is a bipolar map with one edge, `ℓ = r = 1`.  We
show `IsBipolar`, build the representative `CutGlue.oneEdgeRep : Rep 1 1 1`, and exhibit the
frozen predicates `IsXDPGeodesic`, `IsLeftmostGeodesic`, `IsRightmostGeodesic`, `IsLeftPart`,
`IsRightPart` (and the `OfRightmost` variants) and the value `geodLen? X ⟦oneEdgeRep⟧ = some 1`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)
open DirectedDistances.PlanarMap.CombinatorialMap (singleEdge singleEdgeDirected)

namespace BipolarBusemann

namespace CutGlue

namespace OneEdge

abbrev E : DirectedMapWithMissing (Fin 2) := singleEdgeDirected

theorem vertex_eq_iff (a b : Fin 2) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid E.rot) a : MapVertex E) = Quotient.mk _ b ↔ a = b := by
  rw [Quotient.eq (r := Equiv.Perm.SameCycle.setoid E.rot)]
  change (1 : Equiv.Perm (Fin 2)).SameCycle a b ↔ a = b
  exact Equiv.Perm.sameCycle_one

theorem isOuter (d : Fin 2) : E.IsOuter d := by
  change Equiv.Perm.SameCycle _ _ _
  fin_cases d
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by simp [E, singleEdgeDirected, singleEdge, CombinatorialMap.faceSucc]⟩

theorem directedStep_iff (u w : MapVertex E) :
    E.directedStep u w ↔ u = dartTailVertex E 0 ∧ w = dartHeadVertex E 0 := by
  constructor
  · rintro ⟨d, -, ht, rfl, rfl⟩
    have : d = 0 := by simpa [E, singleEdgeDirected] using ht
    subst this
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp [E, singleEdgeDirected], by simp [E, singleEdgeDirected], rfl, rfl⟩

theorem tail_ne_head : dartTailVertex E 0 ≠ dartHeadVertex E 0 := by
  intro h
  have := (vertex_eq_iff 0 (E.edgeInv 0)).mp h
  simp [E, singleEdgeDirected, singleEdge] at this

theorem isBipolar : IsBipolar E where
  noMissing d := by simp [E, singleEdgeDirected]
  planar := DirectedDistances.PlanarMap.CombinatorialMap.singleEdge_isPlanar
  acyclic v hv := by
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hv
    obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp hv
    rw [directedStep_iff] at hb hc
    exact tail_ne_head (hb.1.symm.trans hc.2)
  exists_source := by
    refine ⟨dartTailVertex E 0, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact tail_ne_head ((directedStep_iff _ _).mp hu).2
    · intro w hw
      induction w using Quotient.inductionOn with
      | _ a =>
        fin_cases a
        · rfl
        · exact absurd ⟨dartTailVertex E 0, (directedStep_iff _ _).mpr ⟨rfl, by
            simp [dartHeadVertex, E, singleEdgeDirected, singleEdge]⟩⟩ hw
  exists_sink := by
    refine ⟨dartHeadVertex E 0, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact tail_ne_head ((directedStep_iff _ _).mp hu).1.symm
    · intro w hw
      induction w using Quotient.inductionOn with
      | _ a =>
        fin_cases a
        · exact absurd ⟨dartHeadVertex E 0, (directedStep_iff _ _).mpr ⟨rfl, rfl⟩⟩ hw
        · simp [dartHeadVertex, E, singleEdgeDirected, singleEdge]
  source_outer v _ := by
    induction v using Quotient.inductionOn with
    | _ a => exact ⟨a, isOuter a, rfl⟩
  sink_outer v _ := by
    induction v using Quotient.inductionOn with
    | _ a => exact ⟨a, isOuter a, rfl⟩

theorem leftLen_eq : leftLen E = 1 := by
  unfold leftLen
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩,
    ⟨⟨0, isOuter 0, by simp [E, singleEdgeDirected], by simp [E, singleEdgeDirected]⟩⟩⟩
  obtain ⟨d, -, -, ht⟩ := a
  obtain ⟨d', -, -, ht'⟩ := b
  have h1 : d = 0 := by simpa [E, singleEdgeDirected] using ht
  have h2 : d' = 0 := by simpa [E, singleEdgeDirected] using ht'
  exact Subtype.ext (h1.trans h2.symm)

theorem rightLen_eq : rightLen E = 1 := by
  unfold rightLen
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩,
    ⟨⟨1, isOuter 1, by simp [E, singleEdgeDirected], by simp [E, singleEdgeDirected]⟩⟩⟩
  obtain ⟨d, -, -, ht⟩ := a
  obtain ⟨d', -, -, ht'⟩ := b
  have h1 : d = 1 := by
    fin_cases d
    · exact absurd (by simp [E, singleEdgeDirected]) ht
    · rfl
  have h2 : d' = 1 := by
    fin_cases d'
    · exact absurd (by simp [E, singleEdgeDirected]) ht'
    · rfl
  exact Subtype.ext (h1.trans h2.symm)

end OneEdge

/-- The representative of the one-edge class in `M_{1,1,1}`. -/
def oneEdgeRep : Rep 1 1 1 := ⟨OneEdge.E, OneEdge.isBipolar, OneEdge.leftLen_eq, OneEdge.rightLen_eq⟩

/-- The one-edge class as an element of `MAll`. -/
def oneEdgeClass : MAll := ⟨1, 1, 1, Quotient.mk (isoSetoid 1 1 1) oneEdgeRep⟩

namespace OneEdge

theorem mem_sideDarts_of_mem {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)}
    {d : Fin N} (hd : d ∈ P) (b : Bool) : d ∈ SideDarts M P b :=
  Or.inl hd

theorem isSource_tail : IsSourceV E (dartTailVertex E 0) := by
  rintro ⟨u, hu⟩
  exact tail_ne_head ((directedStep_iff _ _).mp hu).2

theorem isSink_head : IsSinkV E (dartHeadVertex E 0) := by
  rintro ⟨u, hu⟩
  exact tail_ne_head ((directedStep_iff _ _).mp hu).1.symm

theorem path_length_aux {s t : MapVertex E} (hs : s = dartTailVertex E 0)
    (ht : t = dartHeadVertex E 0) (q : Quiver.Path s t) : q.length = 1 := by
  cases q with
  | nil => exact absurd (hs.symm.trans ht) tail_ne_head.symm.symm
  | cons q' e =>
    have hb := ((directedStep_iff _ _).mp
      ⟨e.1.1, e.1.2.1, e.1.2.2, e.2.1, e.2.2⟩).1
    subst hb
    subst hs
    have := DirectedDistances.eq_nil_of_acyclic
      (DirectedDistances.PlanarMap.mapQuiver_acyclic E isBipolar.acyclic) q'
    subst this
    rfl

theorem path_length (q : Quiver.Path (dartTailVertex E 0) (dartHeadVertex E 0)) : q.length = 1 :=
  path_length_aux rfl rfl q

/-- The unique arrow of the one-edge vertex quiver. -/
def arrow : dartTailVertex E 0 ⟶ dartHeadVertex E 0 :=
  ⟨⟨0, by simp [E, singleEdgeDirected], by simp [E, singleEdgeDirected]⟩, rfl, rfl⟩

theorem isXDPGeodesic_zero (X : XDPKind) : IsXDPGeodesic E X [0] := by
  refine ⟨_, _, isSource_tail, isSink_head,
    isDartPathFromTo_single (M := E) 0 (by simp [E, singleEdgeDirected])
      (by simp [E, singleEdgeDirected]), ?_⟩
  have hext : ExtremalPath X arrow.toPath := by
    cases X
    · intro q; rw [path_length q]; rfl
    · intro q; rw [path_length q]; rfl
  exact (dist_eq_iff_extremal X arrow.toPath).mpr hext

theorem only_zero {X : XDPKind} {Q : List (Fin 2)} (hQ : IsXDPGeodesic E X Q) :
    ∀ d ∈ Q, d = 0 := by
  obtain ⟨s, t, -, -, ⟨⟨hpres, -⟩, -⟩, -⟩ := hQ
  intro d hd
  simpa [E, singleEdgeDirected] using (hpres d hd).2

theorem isLeftmostGeodesic_zero (X : XDPKind) : IsLeftmostGeodesic E X [0] :=
  ⟨isXDPGeodesic_zero X, fun Q hQ d hd => by
    rw [only_zero hQ d hd]; exact mem_sideDarts_of_mem (by simp) _⟩

theorem isRightmostGeodesic_zero (X : XDPKind) : IsRightmostGeodesic E X [0] :=
  ⟨isXDPGeodesic_zero X, fun Q hQ d hd => by
    rw [only_zero hQ d hd]; exact mem_sideDarts_of_mem (by simp) _⟩

theorem sideDarts_eq_univ (b : Bool) : SideDarts E [0] b = Set.univ := by
  ext d
  simp only [Set.mem_univ, iff_true]
  fin_cases d
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (by simp [E, singleEdgeDirected, singleEdge]))

theorem part_data (b : Bool) (f : Fin 2 → Fin 2) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin (2 * 1)),
      IsRestriction oneEdgeRep.1 M' ι ∧ Set.range ι = SideDarts oneEdgeRep.1 [0] b ∧
      (∀ d ∈ [(0 : Fin (2 * 1))], ∃ d', ι d' = f d ∧ M'.IsOuter d') ∧
      ∃ M'' : Rep 1 1 1, oneEdgeClass.2.2.2 = Quotient.mk (isoSetoid 1 1 1) M'' ∧
        Nonempty (DIso M''.1 M') := by
  refine ⟨2, E, Function.Embedding.refl _, ⟨fun d => rfl,
    fun d => ⟨1, by omega, rfl, fun j hj hjk => by omega⟩,
    fun d => Iff.rfl, fun d => Iff.rfl⟩, ?_, fun d _ => ⟨f d, rfl, isOuter _⟩,
    oneEdgeRep, rfl, ⟨drefl _⟩⟩
  exact (Set.range_eq_univ.mpr (fun d => ⟨d, rfl⟩)).trans (sideDarts_eq_univ b).symm

theorem isLeftPart_oneEdge (X : XDPKind) : IsLeftPart X oneEdgeRep oneEdgeClass :=
  ⟨[0], isLeftmostGeodesic_zero X, part_data true E.edgeInv⟩

theorem isRightPart_oneEdge (X : XDPKind) : IsRightPart X oneEdgeRep oneEdgeClass :=
  ⟨[0], isLeftmostGeodesic_zero X, part_data false id⟩

theorem isLeftPartOfRightmost_oneEdge (X : XDPKind) :
    IsLeftPartOfRightmost X oneEdgeRep oneEdgeClass :=
  ⟨[0], isRightmostGeodesic_zero X, part_data true E.edgeInv⟩

theorem isRightPartOfRightmost_oneEdge (X : XDPKind) :
    IsRightPartOfRightmost X oneEdgeRep oneEdgeClass :=
  ⟨[0], isRightmostGeodesic_zero X, part_data false id⟩

end OneEdge

/-- `geodLen?` of the one-edge class is `some 1`, for both kinds of geodesics. -/
theorem geodLen?_oneEdge (X : XDPKind) :
    geodLen? X (Quotient.mk (isoSetoid 1 1 1) oneEdgeRep) = some 1 := by
  obtain ⟨h, hh, hall, -⟩ := geodLen?_eq_some_length X oneEdgeRep
  have := hall [0] (OneEdge.isXDPGeodesic_zero X)
  rw [hh]
  simp only [List.length_singleton] at this
  rw [this]

end CutGlue

end BipolarBusemann
