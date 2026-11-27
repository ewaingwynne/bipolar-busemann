/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.IsoGeodesic
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Frozen.Geodesic.IsLeftPart
public import BipolarBusemann.Frozen.Geodesic.IsRightPart
public import BipolarBusemann.Frozen.Geodesic.IsLeftPartOfRightmost
public import BipolarBusemann.Frozen.Geodesic.IsRightPartOfRightmost
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.leftPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.rightPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# `DIso` invariance of restrictions, parts and part functions (packet CG0, part 4)

* `CutGlue.isRestriction_transport`: `IsRestriction` is preserved when the map and the restriction
  are replaced by isomorphic ones (the dart embedding is conjugated);
* `CutGlue.isLeftPart_iff`, `isRightPart_iff`, `isLeftPartOfRightmost_iff`,
  `isRightPartOfRightmost_iff`: the part predicates do not depend on the representative;
* class-level forms: `leftPart?_eq_some_iff`, `rightPart?_eq_some_iff`,
  `leftPartOfRightmost?_eq_some_iff`, `rightPartOfRightmost?_eq_some_iff`, `geodLen?_eq_some_iff`
  and the matching `_eq_none_iff`, each stated for the class `⟦M⟧` of one representative `M`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

section Restriction

variable {N N' N₂ N₂' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {M₂ : DirectedMapWithMissing (Fin N₂)} {M₂' : DirectedMapWithMissing (Fin N₂')}

/-- The dart embedding of the transported restriction. -/
def restrEmb (h : DIso M M₂) (g : DIso M' M₂') (ι : Fin N' ↪ Fin N) : Fin N₂' ↪ Fin N₂ :=
  ⟨fun d => h.e (ι (g.e.symm d)), fun _ _ hab =>
    g.e.symm.injective (ι.injective (h.e.injective hab))⟩

@[simp] theorem restrEmb_apply (h : DIso M M₂) (g : DIso M' M₂') (ι : Fin N' ↪ Fin N)
    (d : Fin N₂') : restrEmb h g ι d = h.e (ι (g.e.symm d)) := rfl

theorem range_restrEmb (h : DIso M M₂) (g : DIso M' M₂') (ι : Fin N' ↪ Fin N) :
    Set.range (restrEmb h g ι) = h.e '' Set.range ι := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨ι (g.e.symm d), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨d, rfl⟩, rfl⟩
    exact ⟨g.e d, by simp⟩

theorem isRestriction_transport (h : DIso M M₂) (g : DIso M' M₂') {ι : Fin N' ↪ Fin N}
    (hr : IsRestriction M M' ι) : IsRestriction M₂ M₂' (restrEmb h g ι) := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have hg : g.e.symm (M₂'.edgeInv d) = M'.edgeInv (g.e.symm d) := (dsymm g).edgeInv d
    simp only [restrEmb_apply, hg, h1, h.edgeInv]
  · obtain ⟨k, hk, hk1, hk2⟩ := h2 (g.e.symm d)
    refine ⟨k, hk, ?_, ?_⟩
    · have hit : ∀ x, h.e (M.rot^[k] x) = M₂.rot^[k] (h.e x) := fun x =>
        (Function.Semiconj.iterate_right (f := h.e) (ga := M.rot) (gb := M₂.rot) h.rot k) x
      have hg : g.e.symm (M₂'.rot d) = M'.rot (g.e.symm d) := (dsymm g).rot d
      simp only [restrEmb_apply, hg]
      rw [← hit, hk1]
    · intro j hj0 hjk hmem
      obtain ⟨y, hy⟩ := hmem
      apply hk2 j hj0 hjk
      have hit : ∀ x, h.e (M.rot^[j] x) = M₂.rot^[j] (h.e x) := fun x =>
        (Function.Semiconj.iterate_right (f := h.e) (ga := M.rot) (gb := M₂.rot) h.rot j) x
      refine ⟨g.e.symm y, h.e.injective ?_⟩
      rw [hit]
      simpa using hy
  · rw [(dsymm g).missing d, h3, h.missing]; rfl
  · rw [(dsymm g).tail d, h4, h.tail]; rfl

end Restriction

section Parts

variable {N N₂ : ℕ} {M : DirectedMapWithMissing (Fin N)} {M₂ : DirectedMapWithMissing (Fin N₂)}

/-- Common core of the four part predicates: the restriction data transport along an isomorphism
of the ambient map, the path being mapped by `h.e`. -/
theorem part_transport (h : DIso M M₂) (P : List (Fin N)) (b : Bool) (f : Fin N → Fin N)
    (f₂ : Fin N₂ → Fin N₂) (hf : ∀ d, h.e (f d) = f₂ (h.e d))
    (R : ∀ {N' : ℕ}, DirectedMapWithMissing (Fin N') → Prop) :
    (∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N),
      IsRestriction M M' ι ∧ Set.range ι = SideDarts M P b ∧
      (∀ d ∈ P, ∃ d', ι d' = f d ∧ M'.IsOuter d') ∧ R M') →
    (∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N₂),
      IsRestriction M₂ M' ι ∧ Set.range ι = SideDarts M₂ (P.map h.e) b ∧
      (∀ d ∈ P.map h.e, ∃ d', ι d' = f₂ d ∧ M'.IsOuter d') ∧ R M') := by
  rintro ⟨N', M', ι, hr, hrange, hout, hR⟩
  refine ⟨N', M', restrEmb h (drefl M') ι, isRestriction_transport h (drefl M') hr, ?_, ?_, hR⟩
  · rw [range_restrEmb, hrange]
    ext x
    obtain ⟨y, rfl⟩ := h.e.surjective x
    rw [h.e.injective.mem_set_image, mem_sideDarts_iff]
  · intro d₂ hd₂
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd₂
    obtain ⟨d', hd', ho⟩ := hout d hd
    exact ⟨d', by simp [restrEmb_apply, drefl, hd', hf], ho⟩

end Parts

section PartsRep

variable {n ℓ r : ℕ}

theorem isLeftPart_of_diso {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) {x : MAll}
    (hx : IsLeftPart X M x) : IsLeftPart X M₂ x := by
  obtain ⟨P, hP, hrest⟩ := hx
  refine ⟨P.map h.e, (isLeftmostGeodesic_iff h X P).mpr hP, ?_⟩
  exact part_transport h P true M.1.edgeInv M₂.1.edgeInv (fun d => h.edgeInv d)
    (fun {N'} M' => ∃ M'' : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')) hrest

theorem isRightPart_of_diso {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) {x : MAll}
    (hx : IsRightPart X M x) : IsRightPart X M₂ x := by
  obtain ⟨P, hP, hrest⟩ := hx
  refine ⟨P.map h.e, (isLeftmostGeodesic_iff h X P).mpr hP, ?_⟩
  exact part_transport h P false id id (fun d => rfl)
    (fun {N'} M' => ∃ M'' : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')) hrest

theorem isLeftPartOfRightmost_of_diso {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1)
    {x : MAll} (hx : IsLeftPartOfRightmost X M x) : IsLeftPartOfRightmost X M₂ x := by
  obtain ⟨P, hP, hrest⟩ := hx
  refine ⟨P.map h.e, (isRightmostGeodesic_iff h X P).mpr hP, ?_⟩
  exact part_transport h P true M.1.edgeInv M₂.1.edgeInv (fun d => h.edgeInv d)
    (fun {N'} M' => ∃ M'' : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')) hrest

theorem isRightPartOfRightmost_of_diso {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1)
    {x : MAll} (hx : IsRightPartOfRightmost X M x) : IsRightPartOfRightmost X M₂ x := by
  obtain ⟨P, hP, hrest⟩ := hx
  refine ⟨P.map h.e, (isRightmostGeodesic_iff h X P).mpr hP, ?_⟩
  exact part_transport h P false id id (fun d => rfl)
    (fun {N'} M' => ∃ M'' : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')) hrest

theorem isLeftPart_iff {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) (x : MAll) :
    IsLeftPart X M x ↔ IsLeftPart X M₂ x :=
  ⟨isLeftPart_of_diso h, isLeftPart_of_diso (dsymm h)⟩

theorem isRightPart_iff {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) (x : MAll) :
    IsRightPart X M x ↔ IsRightPart X M₂ x :=
  ⟨isRightPart_of_diso h, isRightPart_of_diso (dsymm h)⟩

theorem isLeftPartOfRightmost_iff {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) (x : MAll) :
    IsLeftPartOfRightmost X M x ↔ IsLeftPartOfRightmost X M₂ x :=
  ⟨isLeftPartOfRightmost_of_diso h, isLeftPartOfRightmost_of_diso (dsymm h)⟩

theorem isRightPartOfRightmost_iff {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1)
    (x : MAll) : IsRightPartOfRightmost X M x ↔ IsRightPartOfRightmost X M₂ x :=
  ⟨isRightPartOfRightmost_of_diso h, isRightPartOfRightmost_of_diso (dsymm h)⟩

/-- A predicate on representatives and values that is invariant under `DIso` of the
representatives: `∃`-quantification over the representatives of a class collapses. -/
theorem exists_rep_iff {α : Type*} (Q : Rep n ℓ r → α → Prop)
    (hQ : ∀ M M₂ : Rep n ℓ r, DIso M.1 M₂.1 → ∀ a, Q M a → Q M₂ a) (M : Rep n ℓ r) (a : α) :
    (∃ M' : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M' = Quotient.mk (isoSetoid n ℓ r) M ∧
      Q M' a) ↔ Q M a := by
  constructor
  · rintro ⟨M', hM', hQ'⟩
    obtain ⟨hiso⟩ : Nonempty (DIso M'.1 M.1) := Quotient.exact hM'
    exact hQ M' M hiso a hQ'
  · exact fun hq => ⟨M, rfl, hq⟩

/-- The `∃!`-choice used in the frozen `?`-functions, as a statement about one candidate value. -/
theorem dite_choice_eq_some_iff {α : Type*} (p : α → Prop) [Decidable (∃! a, p a)] (x : α) :
    (if h : ∃! a, p a then some h.choose else none) = some x ↔ p x ∧ ∀ y, p y → y = x := by
  by_cases h : ∃! a, p a
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨h.choose_spec.1, fun y hy => h.choose_spec.2 y hy⟩
    · rintro ⟨hx, hy⟩
      exact (h.choose_spec.2 x hx).symm ▸ rfl
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hx, hy⟩
    exact h ⟨x, hx, hy⟩

theorem dite_choice_eq_none_iff {α : Type*} (p : α → Prop) [Decidable (∃! a, p a)] :
    (if h : ∃! a, p a then some h.choose else none) = none ↔ ¬ ∃! a, p a := by
  by_cases h : ∃! a, p a
  · simp [h]
  · simp [h]

theorem leftPart?_eq_some_iff (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    leftPart? X (Quotient.mk (isoSetoid n ℓ r) M) = some x ↔
      IsLeftPart X M x ∧ ∀ y, IsLeftPart X M y → y = x := by
  unfold leftPart?
  rw [dite_choice_eq_some_iff]
  simp only [exists_rep_iff (fun M x => IsLeftPart X M x) (fun _ _ h a ha => isLeftPart_of_diso h ha)]

theorem leftPart?_eq_none_iff (X : XDPKind) (M : Rep n ℓ r) :
    leftPart? X (Quotient.mk (isoSetoid n ℓ r) M) = none ↔ ¬ ∃! x, IsLeftPart X M x := by
  unfold leftPart?
  rw [dite_choice_eq_none_iff]
  simp only [exists_rep_iff (fun M x => IsLeftPart X M x) (fun _ _ h a ha => isLeftPart_of_diso h ha)]

theorem rightPart?_eq_some_iff (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    rightPart? X (Quotient.mk (isoSetoid n ℓ r) M) = some x ↔
      IsRightPart X M x ∧ ∀ y, IsRightPart X M y → y = x := by
  unfold rightPart?
  rw [dite_choice_eq_some_iff]
  simp only [exists_rep_iff (fun M x => IsRightPart X M x)
    (fun _ _ h a ha => isRightPart_of_diso h ha)]

theorem rightPart?_eq_none_iff (X : XDPKind) (M : Rep n ℓ r) :
    rightPart? X (Quotient.mk (isoSetoid n ℓ r) M) = none ↔ ¬ ∃! x, IsRightPart X M x := by
  unfold rightPart?
  rw [dite_choice_eq_none_iff]
  simp only [exists_rep_iff (fun M x => IsRightPart X M x)
    (fun _ _ h a ha => isRightPart_of_diso h ha)]

theorem leftPartOfRightmost?_eq_some_iff (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    leftPartOfRightmost? X (Quotient.mk (isoSetoid n ℓ r) M) = some x ↔
      IsLeftPartOfRightmost X M x ∧ ∀ y, IsLeftPartOfRightmost X M y → y = x := by
  unfold leftPartOfRightmost?
  rw [dite_choice_eq_some_iff]
  simp only [exists_rep_iff (fun M x => IsLeftPartOfRightmost X M x)
    (fun _ _ h a ha => isLeftPartOfRightmost_of_diso h ha)]

theorem leftPartOfRightmost?_eq_none_iff (X : XDPKind) (M : Rep n ℓ r) :
    leftPartOfRightmost? X (Quotient.mk (isoSetoid n ℓ r) M) = none ↔
      ¬ ∃! x, IsLeftPartOfRightmost X M x := by
  unfold leftPartOfRightmost?
  rw [dite_choice_eq_none_iff]
  simp only [exists_rep_iff (fun M x => IsLeftPartOfRightmost X M x)
    (fun _ _ h a ha => isLeftPartOfRightmost_of_diso h ha)]

theorem rightPartOfRightmost?_eq_some_iff (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    rightPartOfRightmost? X (Quotient.mk (isoSetoid n ℓ r) M) = some x ↔
      IsRightPartOfRightmost X M x ∧ ∀ y, IsRightPartOfRightmost X M y → y = x := by
  unfold rightPartOfRightmost?
  rw [dite_choice_eq_some_iff]
  simp only [exists_rep_iff (fun M x => IsRightPartOfRightmost X M x)
    (fun _ _ h a ha => isRightPartOfRightmost_of_diso h ha)]

theorem rightPartOfRightmost?_eq_none_iff (X : XDPKind) (M : Rep n ℓ r) :
    rightPartOfRightmost? X (Quotient.mk (isoSetoid n ℓ r) M) = none ↔
      ¬ ∃! x, IsRightPartOfRightmost X M x := by
  unfold rightPartOfRightmost?
  rw [dite_choice_eq_none_iff]
  simp only [exists_rep_iff (fun M x => IsRightPartOfRightmost X M x)
    (fun _ _ h a ha => isRightPartOfRightmost_of_diso h ha)]

/-- The predicate "`M` has an XDP geodesic of length `m`" is invariant under isomorphism. -/
def HasGeodLen (X : XDPKind) (M : Rep n ℓ r) (m : ℕ) : Prop :=
  ∃ P, IsXDPGeodesic M.1 X P ∧ P.length = m

theorem hasGeodLen_of_diso {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) {m : ℕ}
    (hm : HasGeodLen X M m) : HasGeodLen X M₂ m := by
  obtain ⟨P, hP, hl⟩ := hm
  exact ⟨P.map h.e, (isXDPGeodesic_iff h X P).mpr hP, by simpa using hl⟩

theorem hasGeodLen_iff {X : XDPKind} {M M₂ : Rep n ℓ r} (h : DIso M.1 M₂.1) (m : ℕ) :
    HasGeodLen X M m ↔ HasGeodLen X M₂ m :=
  ⟨hasGeodLen_of_diso h, hasGeodLen_of_diso (dsymm h)⟩

theorem exists_rep_geodLen_iff (X : XDPKind) (M : Rep n ℓ r) (m : ℕ) :
    (∃ M' : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M' = Quotient.mk (isoSetoid n ℓ r) M ∧
      ∃ P, IsXDPGeodesic M'.1 X P ∧ P.length = m) ↔ HasGeodLen X M m :=
  exists_rep_iff (fun M m => HasGeodLen X M m) (fun _ _ h _ ha => hasGeodLen_of_diso h ha) M m

theorem geodLen?_eq_some_iff (X : XDPKind) (M : Rep n ℓ r) (m : ℕ) :
    geodLen? X (Quotient.mk (isoSetoid n ℓ r) M) = some m ↔
      HasGeodLen X M m ∧ ∀ k, HasGeodLen X M k → k = m := by
  unfold geodLen?
  rw [dite_choice_eq_some_iff]
  exact and_congr (exists_rep_geodLen_iff X M m)
    (forall_congr' fun k => imp_congr_left (exists_rep_geodLen_iff X M k))

theorem geodLen?_eq_none_iff (X : XDPKind) (M : Rep n ℓ r) :
    geodLen? X (Quotient.mk (isoSetoid n ℓ r) M) = none ↔ ¬ ∃! m, HasGeodLen X M m := by
  unfold geodLen?
  rw [dite_choice_eq_none_iff]
  refine not_congr (existsUnique_congr fun m => exists_rep_geodLen_iff X M m)

end PartsRep

end CutGlue

end BipolarBusemann
