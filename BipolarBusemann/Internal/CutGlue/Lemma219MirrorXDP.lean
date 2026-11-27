/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Mirror.Class
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic
public import BipolarBusemann.Frozen.Geodesic.IsDartPathFromTo
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV

/-!
# The mirror preserves XDP geodesics (packet CG12, part 1)

The vertex bijection `Mirror.vEquiv M : MapVertex M ≃ MapVertex M.mirror` is an isomorphism of
the dart quivers; hence `XDPKind.dist` is invariant (`dist_mirror`), and a dart list is an XDP
geodesic of `M.mirror` iff it is one of `M` (`isXDPGeodesic_mirror`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver MapDart)

open Quiver

namespace BipolarBusemann

namespace CutGlue

section Quiv

variable {V W : Type*} [Quiver V] [Quiver W]

theorem length_mapPath_eq (F : V ⥤q W) {a b : V} (p : Path a b) :
    (F.mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Prefunctor.mapPath_cons, ih]

theorem ldp_le_prefunctor (F : V ⥤q W) (a b : V) :
    DirectedDistances.ldp a b ≤ DirectedDistances.ldp (F.obj a) (F.obj b) := by
  refine iSup_le fun p => ?_
  have := DirectedDistances.length_le_ldp (F.mapPath p)
  rwa [length_mapPath_eq] at this

theorem sdp_prefunctor_le (F : V ⥤q W) (a b : V) :
    DirectedDistances.sdp (F.obj a) (F.obj b) ≤ DirectedDistances.sdp a b := by
  refine le_iInf fun p => ?_
  have := DirectedDistances.sdp_le_length (F.mapPath p)
  rwa [length_mapPath_eq] at this

end Quiv

variable {N : ℕ}

/-- The dart quiver of `M` maps to that of the mirror, by the vertex bijection and the identity on darts. -/
def mirrorFwd (M : DirectedMapWithMissing (Fin N)) :
    @Prefunctor _ (mapQuiver M) _ (mapQuiver M.mirror) where
  obj := Mirror.vEquiv M
  map {x y} d := ⟨⟨d.1.1, d.1.2⟩,
    (Mirror.vEquiv_dartTailVertex M d.1.1).symm.trans (congrArg _ d.2.1),
    (DirectedMapWithMissing.mirror_dartHeadVertex M d.1.1).symm.trans (congrArg _ d.2.2)⟩

/-- The inverse prefunctor. -/
def mirrorBwd (M : DirectedMapWithMissing (Fin N)) :
    @Prefunctor _ (mapQuiver M.mirror) _ (mapQuiver M) where
  obj := (Mirror.vEquiv M).symm
  map {x y} d := ⟨⟨d.1.1, d.1.2⟩,
    (Equiv.eq_symm_apply _).mpr ((Mirror.vEquiv_dartTailVertex M d.1.1).trans d.2.1),
    (Equiv.eq_symm_apply _).mpr ((DirectedMapWithMissing.mirror_dartHeadVertex M d.1.1).trans d.2.2)⟩

theorem dist_mirror (X : XDPKind) (M : DirectedMapWithMissing (Fin N)) (s t : MapVertex M) :
    X.dist (Mirror.vEquiv M s) (Mirror.vEquiv M t) = X.dist s t := by
  cases X with
  | ldp =>
    refine le_antisymm ?_ (ldp_le_prefunctor (mirrorFwd M) s t)
    have := ldp_le_prefunctor (mirrorBwd M) (Mirror.vEquiv M s) (Mirror.vEquiv M t)
    simp only [mirrorBwd, Equiv.symm_apply_apply] at this
    exact this
  | sdp =>
    have h1 := sdp_prefunctor_le (mirrorFwd M) s t
    have h2 := sdp_prefunctor_le (mirrorBwd M) (Mirror.vEquiv M s) (Mirror.vEquiv M t)
    have h3 : DirectedDistances.sdp s t ≤ DirectedDistances.sdp (Mirror.vEquiv M s) (Mirror.vEquiv M t) := by
      simpa [mirrorBwd] using h2
    have h4 : DirectedDistances.sdp (Mirror.vEquiv M s) (Mirror.vEquiv M t) ≤ DirectedDistances.sdp s t := h1
    show ((DirectedDistances.sdp _ _ : ℕ∞) : WithBot ℕ∞) = ((DirectedDistances.sdp _ _ : ℕ∞) : WithBot ℕ∞)
    rw [le_antisymm h4 h3]

theorem isDartPathFromTo_mirror (M : DirectedMapWithMissing (Fin N)) (s t : MapVertex M)
    (P : List (Fin N)) :
    IsDartPathFromTo M.mirror (Mirror.vEquiv M s) (Mirror.vEquiv M t) P ↔ IsDartPathFromTo M s t P := by
  unfold IsDartPathFromTo IsDartPath
  have hc : ∀ d d' : Fin N, M.mirror.rot.SameCycle (M.mirror.edgeInv d) d' ↔
      M.rot.SameCycle (M.edgeInv d) d' := by
    intro d d'
    change (M.rot⁻¹).SameCycle _ _ ↔ _
    exact Equiv.Perm.sameCycle_inv
  have h1 : ∀ d, dartTailVertex M.mirror d = Mirror.vEquiv M s ↔ dartTailVertex M d = s := by
    intro d
    rw [← Mirror.vEquiv_dartTailVertex]
    exact (Mirror.vEquiv M).apply_eq_iff_eq
  have h2 : ∀ d, dartHeadVertex M.mirror d = Mirror.vEquiv M t ↔ dartHeadVertex M d = t := by
    intro d
    rw [← DirectedMapWithMissing.mirror_dartHeadVertex]
    exact (Mirror.vEquiv M).apply_eq_iff_eq
  have h3 : (Mirror.vEquiv M s = Mirror.vEquiv M t) ↔ s = t := (Mirror.vEquiv M).apply_eq_iff_eq
  refine and_congr (and_congr Iff.rfl ⟨fun h => h.imp fun a b => (hc a b).1, fun h => h.imp fun a b => (hc a b).2⟩) (and_congr ?_ (and_congr ?_ ?_))
  · exact forall₂_congr fun d _ => h1 d
  · exact forall₂_congr fun d _ => h2 d
  · exact imp_congr_right fun _ => h3

theorem isXDPGeodesic_mirror (X : XDPKind) (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) :
    IsXDPGeodesic M.mirror X P ↔ IsXDPGeodesic M X P := by
  unfold IsXDPGeodesic
  constructor
  · rintro ⟨s', t', hs, ht, hp, hd⟩
    obtain ⟨s, rfl⟩ := (Mirror.vEquiv M).surjective s'
    obtain ⟨t, rfl⟩ := (Mirror.vEquiv M).surjective t'
    exact ⟨s, t, (Mirror.isSourceV_mirror_iff M s).mp hs, (Mirror.isSinkV_mirror_iff M t).mp ht,
      (isDartPathFromTo_mirror M s t P).mp hp, by rw [← dist_mirror]; exact hd⟩
  · rintro ⟨s, t, hs, ht, hp, hd⟩
    exact ⟨Mirror.vEquiv M s, Mirror.vEquiv M t, (Mirror.isSourceV_mirror_iff M s).mpr hs,
      (Mirror.isSinkV_mirror_iff M t).mpr ht, (isDartPathFromTo_mirror M s t P).mpr hp,
      by rw [dist_mirror]; exact hd⟩

end CutGlue

end BipolarBusemann

end
