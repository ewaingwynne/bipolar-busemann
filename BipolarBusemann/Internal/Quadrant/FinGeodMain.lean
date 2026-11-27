module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodPaths

/-!
# Barrier-leftmost and barrier-rightmost XDP geodesics from an arbitrary vertex (packet G3, part 3)

Let `M` be a bipolar map with source `s` and sink `t`, `x` a vertex and `Lx` a directed path from
`s` to `x` (it exists: `exists_extension`).  For a directed dart path `g` from `x` to `t` the
extended path `Lx ++ g` is a simple source-sink path of `M`, so its closed sides
`SideDarts M (Lx ++ g) c` make sense.

* `IsLeftmostDirected`, `IsRightmostDirected`: extreme directed paths from `x` (the barrier of
  Definition 3.5): all directed paths from `x` lie in the closed right (resp. left) side.
* `IsBarrierLeftmost`, `IsBarrierRightmost`: an XDP geodesic from `x` to the sink such that every
  XDP geodesic from `x` lies in the region between it and the barrier.
* `exists_unique_barrierLeftmost`, `exists_unique_barrierRightmost`: existence and uniqueness.

The extension `Lx` is the extension trick: the paths `Lx ++ g` form a splice family
(`spliceFamily_ext`), so the lexicographic-minimum argument of the leftmost geodesic of a bipolar
map applies verbatim.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- An extension of `x`: a directed path from the source to `x`. -/
theorem exists_extension (hB : IsBipolar M) {s : MapVertex M} (hs : IsSourceV M s)
    (x : MapVertex M) : ∃ Lx : List (Fin N), IsDartPathFromTo M s x Lx := by
  obtain ⟨p⟩ := reachable_from_source hB hs x
  obtain ⟨P, hP, -⟩ := exists_dartPath_of_path p
  exact ⟨P, hP⟩

/-- `R` is the leftmost directed path from `x` to `t` (relative to the extension `Lx`): every
directed path from `x` lies in the closed right side of `Lx ++ R`. -/
def IsLeftmostDirected (M : DirectedMapWithMissing (Fin N)) (x t : MapVertex M)
    (Lx R : List (Fin N)) : Prop :=
  IsDartPathFromTo M x t R ∧
    ∀ g, IsDartPathFromTo M x t g → ∀ d ∈ Lx ++ g, d ∈ SideDarts M (Lx ++ R) false

/-- `R` is the rightmost directed path from `x` to `t` (relative to the extension `Lx`). -/
def IsRightmostDirected (M : DirectedMapWithMissing (Fin N)) (x t : MapVertex M)
    (Lx R : List (Fin N)) : Prop :=
  IsDartPathFromTo M x t R ∧
    ∀ g, IsDartPathFromTo M x t g → ∀ d ∈ Lx ++ g, d ∈ SideDarts M (Lx ++ R) true

/-- The region between the path `P` and the barrier `B`: the closed side `c` of `P` meeting the
closed opposite side of `B`. -/
def BarrierRegion (M : DirectedMapWithMissing (Fin N)) (P B : List (Fin N)) (c : Bool) :
    Set (Fin N) :=
  SideDarts M P c ∩ SideDarts M B (!c)

/-- `g` is the barrier-leftmost XDP geodesic from `x` to `t`: an XDP geodesic such that every XDP
geodesic from `x` lies in the region right of `Lx ++ g` and left of the barrier `Lx ++ R`
(Definition 3.5 of the paper, for a finite map). -/
def IsBarrierLeftmost (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (x t : MapVertex M)
    (Lx R g : List (Fin N)) : Prop :=
  IsDartGeodesic M X x t g ∧
    ∀ g', IsDartGeodesic M X x t g' → ∀ d ∈ Lx ++ g', d ∈ BarrierRegion M (Lx ++ g) (Lx ++ R) false

/-- Mirror image: the barrier-rightmost XDP geodesic. -/
def IsBarrierRightmost (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (x t : MapVertex M)
    (Lx R g : List (Fin N)) : Prop :=
  IsDartGeodesic M X x t g ∧
    ∀ g', IsDartGeodesic M X x t g' → ∀ d ∈ Lx ++ g', d ∈ BarrierRegion M (Lx ++ g) (Lx ++ R) true

theorem exists_geodTo (hB : IsBipolar M) (X : XDPKind) {t : MapVertex M} (x : MapVertex M)
    (ht : IsSinkV M t) : (GeodTo M X x t).Nonempty := by
  obtain ⟨p, hp⟩ := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic M hB.acyclic)
    (reachable_to_sink hB ht x)
  obtain ⟨P, hP, hl⟩ := exists_dartPath_of_path p
  exact ⟨P, hP, by rw [hl]; exact (dist_eq_iff_extremal X p).mpr hp⟩

theorem exists_pathsTo (hB : IsBipolar M) {t : MapVertex M} (x : MapVertex M)
    (ht : IsSinkV M t) : (PathsTo M x t).Nonempty := by
  obtain ⟨p⟩ := reachable_to_sink hB ht x
  obtain ⟨P, hP, -⟩ := exists_dartPath_of_path p
  exact ⟨P, hP⟩

theorem extFam_nonempty {x t : MapVertex M} {Lx : List (Fin N)} {F : Set (List (Fin N))}
    (hne : F.Nonempty) : (ExtFam Lx F).Nonempty := by
  obtain ⟨g, hg⟩ := hne
  exact ⟨Lx ++ g, g, hg, rfl⟩

section Setup

variable {s x t : MapVertex M} {Lx : List (Fin N)}

/-- The leftmost directed path from `x` to the sink exists. -/
theorem exists_leftmostDirected (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hLx : IsDartPathFromTo M s x Lx) : ∃ R, IsLeftmostDirected M x t Lx R := by
  obtain ⟨P, ⟨R, hR, rfl⟩, hP⟩ := exists_leftmost_family hB
    (spliceFamily_ext hB hs ht hLx (fromFam_pathsTo hB x t))
    (extFam_nonempty (x := x) (t := t) (exists_pathsTo hB x ht))
  exact ⟨R, hR, fun g hg d hd => hP _ ⟨g, hg, rfl⟩ d hd⟩

/-- The rightmost directed path from `x` to the sink exists. -/
theorem exists_rightmostDirected (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hLx : IsDartPathFromTo M s x Lx) : ∃ R, IsRightmostDirected M x t Lx R := by
  obtain ⟨P, ⟨R, hR, rfl⟩, hP⟩ := exists_rightmost_family hB
    (spliceFamily_ext hB hs ht hLx (fromFam_pathsTo hB x t))
    (extFam_nonempty (x := x) (t := t) (exists_pathsTo hB x ht))
  exact ⟨R, hR, fun g hg d hd => hP _ ⟨g, hg, rfl⟩ d hd⟩

theorem extFam_geod_length (hB : IsBipolar M) (X : XDPKind) :
    ∀ P ∈ ExtFam Lx (GeodTo M X x t), ∀ Q ∈ ExtFam Lx (GeodTo M X x t), P.length = Q.length := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  have := hg.2.symm.trans hg'.2
  have := dnat_inj this
  simp [this]

/-- Existence of the leftmost member of the extended geodesic family, in terms of `g`. -/
theorem exists_leftmost_geod (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) :
    ∃ g, IsDartGeodesic M X x t g ∧
      ∀ g', IsDartGeodesic M X x t g' → ∀ d ∈ Lx ++ g', d ∈ SideDarts M (Lx ++ g) false := by
  obtain ⟨P, ⟨g, hg, rfl⟩, hP⟩ := exists_leftmost_family hB
    (spliceFamily_ext hB hs ht hLx (fromFam_geodTo hB X x t))
    (extFam_nonempty (x := x) (t := t) (exists_geodTo hB X x ht))
  exact ⟨g, hg, fun g' hg' d hd => hP _ ⟨g', hg', rfl⟩ d hd⟩

theorem exists_rightmost_geod (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) :
    ∃ g, IsDartGeodesic M X x t g ∧
      ∀ g', IsDartGeodesic M X x t g' → ∀ d ∈ Lx ++ g', d ∈ SideDarts M (Lx ++ g) true := by
  obtain ⟨P, ⟨g, hg, rfl⟩, hP⟩ := exists_rightmost_family hB
    (spliceFamily_ext hB hs ht hLx (fromFam_geodTo hB X x t))
    (extFam_nonempty (x := x) (t := t) (exists_geodTo hB X x ht))
  exact ⟨g, hg, fun g' hg' d hd => hP _ ⟨g', hg', rfl⟩ d hd⟩

theorem leftmost_geod_unique (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {g g' : List (Fin N)}
    (hg : IsDartGeodesic M X x t g)
    (h1 : ∀ k, IsDartGeodesic M X x t k → ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g) false)
    (hg' : IsDartGeodesic M X x t g')
    (h2 : ∀ k, IsDartGeodesic M X x t k → ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g') false) :
    g = g' := by
  have := extreme_family_unique hB (spliceFamily_ext hB hs ht hLx (fromFam_geodTo hB X x t))
    (extFam_geod_length hB X) false (P := Lx ++ g) (P' := Lx ++ g') ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h1 k hk) (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h2 k hk)
  exact List.append_cancel_left this

theorem rightmost_geod_unique (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {g g' : List (Fin N)}
    (hg : IsDartGeodesic M X x t g)
    (h1 : ∀ k, IsDartGeodesic M X x t k → ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g) true)
    (hg' : IsDartGeodesic M X x t g')
    (h2 : ∀ k, IsDartGeodesic M X x t k → ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g') true) :
    g = g' := by
  have := extreme_family_unique hB (spliceFamily_ext hB hs ht hLx (fromFam_geodTo hB X x t))
    (extFam_geod_length hB X) true (P := Lx ++ g) (P' := Lx ++ g') ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h1 k hk) (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h2 k hk)
  exact List.append_cancel_left this

/-- **S36.6, leftmost case.**  For a finite bipolar map, a vertex `x`, an extension `Lx` and the
rightmost directed path `R` from `x` (the barrier), there is exactly one barrier-leftmost XDP
geodesic from `x` to the sink. -/
theorem exists_unique_barrierLeftmost (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {R : List (Fin N)}
    (hR : IsRightmostDirected M x t Lx R) : ∃! g, IsBarrierLeftmost M X x t Lx R g := by
  obtain ⟨g, hg, hgl⟩ := exists_leftmost_geod hB X hs ht hLx
  have key : ∀ g, IsDartGeodesic M X x t g → (∀ k, IsDartGeodesic M X x t k →
      ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g) false) → IsBarrierLeftmost M X x t Lx R g :=
    fun g hg hgl => ⟨hg, fun k hk d hd => ⟨hgl k hk d hd, hR.2 k hk.1 d hd⟩⟩
  refine ⟨g, key g hg hgl, fun g' hg' => ?_⟩
  exact leftmost_geod_unique hB X hs ht hLx hg'.1 (fun k hk d hd => (hg'.2 k hk d hd).1) hg hgl

/-- **S36.6, rightmost case** (left and right exchanged). -/
theorem exists_unique_barrierRightmost (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {R : List (Fin N)}
    (hR : IsLeftmostDirected M x t Lx R) : ∃! g, IsBarrierRightmost M X x t Lx R g := by
  obtain ⟨g, hg, hgl⟩ := exists_rightmost_geod hB X hs ht hLx
  have key : ∀ g, IsDartGeodesic M X x t g → (∀ k, IsDartGeodesic M X x t k →
      ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g) true) → IsBarrierRightmost M X x t Lx R g :=
    fun g hg hgl => ⟨hg, fun k hk d hd => ⟨hgl k hk d hd, hR.2 k hk.1 d hd⟩⟩
  refine ⟨g, key g hg hgl, fun g' hg' => ?_⟩
  exact rightmost_geod_unique hB X hs ht hLx hg'.1 (fun k hk d hd => (hg'.2 k hk d hd).1) hg hgl

/-- The leftmost directed path from `x` is unique. -/
theorem leftmostDirected_unique (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hLx : IsDartPathFromTo M s x Lx) {R R' : List (Fin N)} (h : IsLeftmostDirected M x t Lx R)
    (h' : IsLeftmostDirected M x t Lx R') : R = R' := by
  have := extreme_family_unique_gen hB (spliceFamily_ext hB hs ht hLx (fromFam_pathsTo hB x t))
    false (P := Lx ++ R) (P' := Lx ++ R') ⟨R, h.1, rfl⟩ ⟨R', h'.1, rfl⟩
    (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h.2 k hk) (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h'.2 k hk)
  exact List.append_cancel_left this

/-- The rightmost directed path from `x` is unique. -/
theorem rightmostDirected_unique (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hLx : IsDartPathFromTo M s x Lx) {R R' : List (Fin N)} (h : IsRightmostDirected M x t Lx R)
    (h' : IsRightmostDirected M x t Lx R') : R = R' := by
  have := extreme_family_unique_gen hB (spliceFamily_ext hB hs ht hLx (fromFam_pathsTo hB x t))
    true (P := Lx ++ R) (P' := Lx ++ R') ⟨R, h.1, rfl⟩ ⟨R', h'.1, rfl⟩
    (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h.2 k hk) (fun Q ⟨k, hk, hQ⟩ => hQ ▸ h'.2 k hk)
  exact List.append_cancel_left this

end Setup

end FinGeod

end BipolarBusemann

end
