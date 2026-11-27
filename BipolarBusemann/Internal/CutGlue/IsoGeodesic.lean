/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.IsoFaces
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic
public import BipolarBusemann.Frozen.Geodesic.IsLeftmostGeodesic
public import BipolarBusemann.Frozen.Geodesic.IsRightmostGeodesic

/-!
# `DIso` transport of distances and geodesics (packet CG0, part 3)

* `CutGlue.vtxPrefunctor h : MapVertex M ⥤q MapVertex M'`, the quiver isomorphism of vertex
  quivers induced by `h : DIso M M'`;
* `CutGlue.dist_vtxEquiv`: `X.dist (vtxEquiv h a) (vtxEquiv h b) = X.dist a b`;
* `CutGlue.isXDPGeodesic_iff`, `isLeftmostGeodesic_iff`, `isRightmostGeodesic_iff`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

/-- The prefunctor of vertex quivers induced by an isomorphism. -/
def vtxPrefunctor (h : DIso M M') : MapVertex M ⥤q MapVertex M' where
  obj := vtxEquiv h
  map {x y} a := ⟨⟨h.e a.1.1, (h.missing _).not.mp a.1.2.1, (h.tail _).mp a.1.2.2⟩,
    by rw [← vtxEquiv_tail, a.2.1], by rw [← vtxEquiv_head, a.2.2]⟩

theorem length_mapPath_vtx (h : DIso M M') {a b : MapVertex M} (p : Quiver.Path a b) :
    ((vtxPrefunctor h).mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((vtxPrefunctor h).mapPath p).length + 1 = p.length + 1
    rw [ih]

theorem ldp_le_vtx (h : DIso M M') (a b : MapVertex M) :
    DirectedDistances.ldp a b ≤ DirectedDistances.ldp (vtxEquiv h a) (vtxEquiv h b) := by
  apply iSup_le
  intro p
  have := DirectedDistances.length_le_ldp ((vtxPrefunctor h).mapPath p)
  rwa [length_mapPath_vtx] at this

theorem sdp_le_vtx (h : DIso M M') (a b : MapVertex M) :
    DirectedDistances.sdp (vtxEquiv h a) (vtxEquiv h b) ≤ DirectedDistances.sdp a b := by
  apply le_iInf
  intro p
  have := DirectedDistances.sdp_le_length ((vtxPrefunctor h).mapPath p)
  rwa [length_mapPath_vtx] at this

theorem ldp_vtxEquiv (h : DIso M M') (a b : MapVertex M) :
    DirectedDistances.ldp (vtxEquiv h a) (vtxEquiv h b) = DirectedDistances.ldp a b := by
  refine le_antisymm ?_ (ldp_le_vtx h a b)
  have := ldp_le_vtx (dsymm h) (vtxEquiv h a) (vtxEquiv h b)
  rwa [vtxEquiv_symm, vtxEquiv_symm] at this

theorem sdp_vtxEquiv (h : DIso M M') (a b : MapVertex M) :
    DirectedDistances.sdp (vtxEquiv h a) (vtxEquiv h b) = DirectedDistances.sdp a b := by
  refine le_antisymm (sdp_le_vtx h a b) ?_
  have := sdp_le_vtx (dsymm h) (vtxEquiv h a) (vtxEquiv h b)
  rwa [vtxEquiv_symm, vtxEquiv_symm] at this

/-- The XDP distance between two vertices is invariant under isomorphism. -/
theorem dist_vtxEquiv (h : DIso M M') (X : XDPKind) (a b : MapVertex M) :
    X.dist (vtxEquiv h a) (vtxEquiv h b) = X.dist a b := by
  cases X
  · exact ldp_vtxEquiv h a b
  · exact congrArg _ (sdp_vtxEquiv h a b)

theorem isXDPGeodesic_iff (h : DIso M M') (X : XDPKind) (P : List (Fin N)) :
    IsXDPGeodesic M' X (P.map h.e) ↔ IsXDPGeodesic M X P := by
  unfold IsXDPGeodesic
  constructor
  · rintro ⟨s', t', hs, ht, hp, hd⟩
    obtain ⟨s, rfl⟩ := (vtxEquiv h).surjective s'
    obtain ⟨t, rfl⟩ := (vtxEquiv h).surjective t'
    refine ⟨s, t, (isSourceV_iff h s).mp hs, (isSinkV_iff h t).mp ht,
      (isDartPathFromTo_iff h s t P).mp hp, ?_⟩
    rwa [dist_vtxEquiv, List.length_map] at hd
  · rintro ⟨s, t, hs, ht, hp, hd⟩
    refine ⟨vtxEquiv h s, vtxEquiv h t, (isSourceV_iff h s).mpr hs, (isSinkV_iff h t).mpr ht,
      (isDartPathFromTo_iff h s t P).mpr hp, ?_⟩
    rwa [dist_vtxEquiv, List.length_map]

theorem exists_map_eq (h : DIso M M') (Q : List (Fin N')) : ∃ P : List (Fin N), Q = P.map h.e :=
  ⟨Q.map h.e.symm, by simp [List.map_map]⟩

theorem isLeftmostGeodesic_iff (h : DIso M M') (X : XDPKind) (P : List (Fin N)) :
    IsLeftmostGeodesic M' X (P.map h.e) ↔ IsLeftmostGeodesic M X P := by
  unfold IsLeftmostGeodesic
  refine and_congr (isXDPGeodesic_iff h X P) ⟨fun hall Q hQ d hd => ?_, fun hall Q' hQ' d' hd' => ?_⟩
  · have := hall (Q.map h.e) ((isXDPGeodesic_iff h X Q).mpr hQ) (h.e d)
      (List.mem_map_of_injective h.e.injective |>.mpr hd)
    exact (mem_sideDarts_iff h P false d).mp this
  · obtain ⟨Q, rfl⟩ := exists_map_eq h Q'
    obtain ⟨d, rfl⟩ := h.e.surjective d'
    have hd : d ∈ Q := (List.mem_map_of_injective h.e.injective).mp hd'
    exact (mem_sideDarts_iff h P false d).mpr (hall Q ((isXDPGeodesic_iff h X Q).mp hQ') d hd)

theorem isRightmostGeodesic_iff (h : DIso M M') (X : XDPKind) (P : List (Fin N)) :
    IsRightmostGeodesic M' X (P.map h.e) ↔ IsRightmostGeodesic M X P := by
  unfold IsRightmostGeodesic
  refine and_congr (isXDPGeodesic_iff h X P) ⟨fun hall Q hQ d hd => ?_, fun hall Q' hQ' d' hd' => ?_⟩
  · have := hall (Q.map h.e) ((isXDPGeodesic_iff h X Q).mpr hQ) (h.e d)
      (List.mem_map_of_injective h.e.injective |>.mpr hd)
    exact (mem_sideDarts_iff h P true d).mp this
  · obtain ⟨Q, rfl⟩ := exists_map_eq h Q'
    obtain ⟨d, rfl⟩ := h.e.surjective d'
    have hd : d ∈ Q := (List.mem_map_of_injective h.e.injective).mp hd'
    exact (mem_sideDarts_iff h P true d).mpr (hall Q ((isXDPGeodesic_iff h X Q).mp hQ') d hd)

end CutGlue

end BipolarBusemann
