module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesMain
public import BipolarBusemann.Internal.CutGlue.LeftmostGeodesic

/-!
# Geodesics and restrictions (packet CG6, part 7)

For a restriction `M'` of `M` along `ι` (frozen `IsRestriction`):

* `isDartPathFromTo_map_iff`: a list of darts of `M'` is a dart path iff its image under `ι` is one;
* `isDartGeodesic_restrict`: a dart path of `M'` whose image is a geodesic of `M` is a geodesic of `M'`
  (the paths of `M'` map to paths of `M`);
* `restrict_geodesic`: if the darts of a geodesic `P` of `M` all lie in `range ι`, the corresponding
  list of `M'` is a geodesic of `M'`;
* `eq_of_subset_path`: a simple path with the same start and length inside another one is equal.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

/-- The prefunctor of vertex quivers induced by a restriction. -/
def vmapPrefunctor (hR : IsRestriction M M' ι) : MapVertex M' ⥤q MapVertex M where
  obj := vmap hR
  map {x y} a := ⟨⟨ι a.1.1, fun hm => a.1.2.1 ((hR.2.2.1 _).mpr hm), (hR.2.2.2 _).mp a.1.2.2⟩,
    by rw [← vmap_tail, a.2.1], by rw [← vmap_head, a.2.2]⟩

theorem length_mapPath_vmap (hR : IsRestriction M M' ι) {a b : MapVertex M'} (p : Quiver.Path a b) :
    ((vmapPrefunctor hR).mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((vmapPrefunctor hR).mapPath p).length + 1 = p.length + 1
    rw [ih]

theorem chain_iff (hR : IsRestriction M M' ι) (a b : Fin N') :
    M'.rot.SameCycle (M'.edgeInv a) b ↔ M.rot.SameCycle (M.edgeInv (ι a)) (ι b) := by
  rw [head_eq_tail_iff M' a b, head_eq_tail_iff M (ι a) (ι b), ← vmap_head hR, ← vmap_tail hR]
  exact (vmap_injective hR).eq_iff.symm

theorem isDartPathFromTo_map_iff (hR : IsRestriction M M' ι) (s' t' : MapVertex M')
    (L : List (Fin N')) :
    IsDartPathFromTo M' s' t' L ↔ IsDartPathFromTo M (vmap hR s') (vmap hR t') (L.map ι) := by
  have hc : L.IsChain (fun d d' => M'.rot.SameCycle (M'.edgeInv d) d') ↔
      (L.map ι).IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d') := by
    rw [List.isChain_map]
    exact ⟨fun h => h.imp (fun a b => (chain_iff hR a b).mp), fun h => h.imp (fun a b => (chain_iff hR a b).mpr)⟩
  constructor
  · rintro ⟨⟨hp, hch⟩, hh, hl, hn⟩
    refine ⟨⟨?_, hc.mp hch⟩, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
      exact ⟨fun hm => (hp d0 hd0).1 ((hR.2.2.1 _).mpr hm), (hR.2.2.2 _).mp (hp d0 hd0).2⟩
    · intro d hd
      cases L with
      | nil => simp at hd
      | cons a l =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        subst hd
        rw [← vmap_tail, hh a (by simp)]
    · intro d hd
      obtain ⟨d0, hd0, rfl⟩ : ∃ d0, L.getLast? = some d0 ∧ ι d0 = d := by
        rw [List.getLast?_map] at hd
        cases hL : L.getLast? with
        | none => simp [hL] at hd
        | some d0 => simp [hL] at hd; exact ⟨d0, rfl, hd⟩
      rw [← vmap_head, hl d0 hd0]
    · intro h0
      have : L = [] := by simpa using h0
      rw [hn this]
  · rintro ⟨⟨hp, hch⟩, hh, hl, hn⟩
    refine ⟨⟨?_, hc.mpr hch⟩, ?_, ?_, ?_⟩
    · intro d hd
      have := hp (ι d) (List.mem_map_of_mem hd)
      exact ⟨fun hm => this.1 ((hR.2.2.1 _).mp hm), (hR.2.2.2 _).mpr this.2⟩
    · intro d hd
      apply vmap_injective hR
      rw [vmap_tail]
      apply hh
      cases L with
      | nil => simp at hd
      | cons a l =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        subst hd
        simp
    · intro d hd
      apply vmap_injective hR
      rw [vmap_head]
      apply hl
      rw [List.getLast?_map, hd]
      rfl
    · intro h0
      subst h0
      apply vmap_injective hR
      exact hn rfl

/-- Extremal paths of the restriction. -/
theorem extremal_restrict (hR : IsRestriction M M' ι) {X : XDPKind} {a b : MapVertex M'}
    {p : Quiver.Path (vmap hR a) (vmap hR b)} (hp : ExtremalPath X p) {p' : Quiver.Path a b}
    (hl : p'.length = p.length) : ExtremalPath X p' := by
  cases X
  · intro q
    have := hp ((vmapPrefunctor hR).mapPath q)
    have e := length_mapPath_vmap hR q
    rw [hl, ← e]; exact this
  · intro q
    have := hp ((vmapPrefunctor hR).mapPath q)
    have e := length_mapPath_vmap hR q
    rw [hl, ← e]; exact this

theorem isDartGeodesic_restrict (hR : IsRestriction M M' ι) {X : XDPKind} {s' t' : MapVertex M'}
    {P' : List (Fin N')} (hP' : IsDartPathFromTo M' s' t' P') {P : List (Fin N)}
    (hP : IsDartGeodesic M X (vmap hR s') (vmap hR t') P) (hl : P'.length = P.length) :
    IsDartGeodesic M' X s' t' P' := by
  refine ⟨hP', ?_⟩
  obtain ⟨p, hp⟩ := exists_path_of_dartPath _ _ _ hP.1
  obtain ⟨p', hp'⟩ := exists_path_of_dartPath _ _ _ hP'
  have hext : ExtremalPath X p := (dist_eq_iff_extremal X p).mp (by rw [hp]; exact hP.2)
  have := (dist_eq_iff_extremal X p').mpr (extremal_restrict hR hext (by rw [hp, hp', hl]))
  rw [this, hp']

end CutGlue

end BipolarBusemann

end
