/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicPath
public import BipolarBusemann.Internal.CutGlue.IsoParts
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Geodesic.IsXDPGeodesic
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# Geodesics in bipolar maps (packet CG1)

For `IsBipolar M` and every `XDPKind`:

* `CutGlue.exists_isXDPGeodesic`: an XDP geodesic from the source to the sink exists;
* `CutGlue.isXDPGeodesic_length_eq`: all XDP geodesics have the same length, and
  `CutGlue.exists_geodLength` gives it as the natural number `h` with `X.dist s t = h`;
* `CutGlue.geodesic_prefix_suffix`: the prefix property (a prefix and the matching suffix of a
  geodesic are geodesics between their endpoints, `IsDartGeodesic`);
* `CutGlue.geodLen?_eq_some_length`: `geodLen?` of the class of a representative is `some h`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-! ### Extremal quiver paths and `XDPKind.dist` -/

/-- A quiver path is extremal for `X`: longest for `ldp`, shortest for `sdp`. -/
def ExtremalPath (X : XDPKind) {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b) : Prop :=
  match X with
  | .ldp => DirectedDistances.IsLongest p
  | .sdp => DirectedDistances.IsShortest p

theorem dist_eq_iff_extremal (X : XDPKind) {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) :
    X.dist a b = (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞) ↔ ExtremalPath X p := by
  cases X
  · change DirectedDistances.ldp a b = _ ↔ DirectedDistances.IsLongest p
    constructor
    · intro h q
      have := DirectedDistances.length_le_ldp q
      rw [h] at this
      exact_mod_cast this
    · intro h
      refine le_antisymm (iSup_le fun q => ?_) (DirectedDistances.length_le_ldp p)
      exact_mod_cast h q
  · change ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞) = _ ↔ DirectedDistances.IsShortest p
    rw [WithBot.coe_inj, eq_comm]
    exact (DirectedDistances.isShortest_iff_length_eq_sdp p).symm

theorem extremalPath_comp (X : XDPKind) {V : Type*} [Quiver V] {a b c : V}
    {p : Quiver.Path a b} {q : Quiver.Path b c} (h : ExtremalPath X (p.comp q)) :
    ExtremalPath X p ∧ ExtremalPath X q := by
  cases X
  · exact ⟨DirectedDistances.IsLongest.of_comp_left h, DirectedDistances.IsLongest.of_comp_right h⟩
  · exact ⟨DirectedDistances.IsShortest.of_comp_left h, DirectedDistances.IsShortest.of_comp_right h⟩

theorem exists_extremalPath (X : XDPKind) {V : Type*} [Quiver V] [Fintype V]
    (hac : DirectedDistances.acyclic V) {a b : V} (hr : Quiver.Reachable a b) :
    ∃ p : Quiver.Path a b, ExtremalPath X p := by
  cases X
  · exact DirectedDistances.exists_isLongest hac hr
  · exact DirectedDistances.exists_isShortest hr

/-! ### Reachability from the source to the sink -/

theorem exists_sink_reachable (hac : M.IsAcyclic) (v : MapVertex M) :
    ∃ u, IsSinkV M u ∧ Quiver.Reachable v u := by
  classical
  have : IsTrans (MapVertex M) (fun w v => Relation.TransGen M.directedStep v w) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hbc hab⟩
  have : Std.Irrefl (fun w v : MapVertex M => Relation.TransGen M.directedStep v w) :=
    ⟨fun a ha => hac a ha⟩
  have hwf : WellFounded (fun w v : MapVertex M => M.directedStep v w) :=
    Subrelation.wf (fun h => Relation.TransGen.single h)
      (Finite.wellFounded_of_trans_of_irrefl
        (fun w v : MapVertex M => Relation.TransGen M.directedStep v w))
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hv : ∃ w, M.directedStep v w
    · obtain ⟨w, hw⟩ := hv
      obtain ⟨u, hu, ⟨p⟩⟩ := ih w hw
      obtain ⟨d, hm, ht, hd1, hd2⟩ := hw
      let a : v ⟶ w := ⟨⟨d, hm, ht⟩, hd1, hd2⟩
      exact ⟨u, hu, ⟨a.toPath.comp p⟩⟩
    · exact ⟨v, hv, ⟨Quiver.Path.nil⟩⟩

theorem reachable_source_sink (hB : IsBipolar M) {s t : MapVertex M} (_hs : IsSourceV M s)
    (ht : IsSinkV M t) : Quiver.Reachable s t := by
  obtain ⟨u, hu, hr⟩ := exists_sink_reachable hB.acyclic s
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  rw [ht₀ u hu, ← ht₀ t ht] at hr
  exact hr

/-! ### Existence, equal lengths -/

theorem exists_isXDPGeodesic (hB : IsBipolar M) (X : XDPKind) :
    ∃ P, IsXDPGeodesic M X P := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨p, hp⟩ := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic M hB.acyclic)
    (reachable_source_sink hB hs ht)
  obtain ⟨P, hP, hl⟩ := exists_dartPath_of_path p
  exact ⟨P, s, t, hs, ht, hP, by rw [hl]; exact (dist_eq_iff_extremal X p).mpr hp⟩

theorem isXDPGeodesic_length_eq (hB : IsBipolar M) {X : XDPKind} {P Q : List (Fin N)}
    (hP : IsXDPGeodesic M X P) (hQ : IsXDPGeodesic M X Q) : P.length = Q.length := by
  obtain ⟨s, t, hs, ht, -, hd⟩ := hP
  obtain ⟨s', t', hs', ht', -, hd'⟩ := hQ
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  rw [hs₀ s hs, ht₀ t ht] at hd
  rw [hs₀ s' hs', ht₀ t' ht'] at hd'
  have := hd.symm.trans hd'
  exact_mod_cast this

/-- The common length of the XDP geodesics of a bipolar map, as a natural number: it is the
value of `XDPKind.dist` between the source and the sink. -/
theorem exists_geodLength (hB : IsBipolar M) (X : XDPKind) :
    ∃ h : ℕ, (∃ P, IsXDPGeodesic M X P ∧ P.length = h) ∧
      (∀ P, IsXDPGeodesic M X P → P.length = h) ∧
      ∃ s t : MapVertex M, IsSourceV M s ∧ IsSinkV M t ∧
        X.dist s t = (((h : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨P, hP⟩ := exists_isXDPGeodesic hB X
  refine ⟨P.length, ⟨P, hP, rfl⟩, fun Q hQ => isXDPGeodesic_length_eq hB hQ hP, ?_⟩
  obtain ⟨s, t, hs, ht, -, hd⟩ := hP
  exact ⟨s, t, hs, ht, hd⟩

/-! ### Prefix property -/

/-- `P` is a directed dart path from `s` to `t` of length `X.dist s t`: an XDP geodesic between two
arbitrary vertices. -/
def IsDartGeodesic (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (s t : MapVertex M)
    (P : List (Fin N)) : Prop :=
  IsDartPathFromTo M s t P ∧ X.dist s t = (((P.length : ℕ) : ℕ∞) : WithBot ℕ∞)

/-- The prefix property: for every `i`, the first `i` darts of an XDP geodesic form an XDP geodesic
from the source to an intermediate vertex `v`, and the remaining darts one from `v` to the sink. -/
theorem geodesic_prefix_suffix {X : XDPKind} {P : List (Fin N)} (hP : IsXDPGeodesic M X P)
    (i : ℕ) :
    ∃ s t v : MapVertex M, IsSourceV M s ∧ IsSinkV M t ∧
      IsDartGeodesic M X s v (P.take i) ∧ IsDartGeodesic M X v t (P.drop i) := by
  obtain ⟨s, t, hs, ht, hp, hd⟩ := hP
  have hp' := hp
  rw [← List.take_append_drop i P, isDartPathFromTo_append_iff] at hp'
  obtain ⟨v, h1, h2⟩ := hp'
  obtain ⟨p1, hp1⟩ := exists_path_of_dartPath _ _ _ h1
  obtain ⟨p2, hp2⟩ := exists_path_of_dartPath _ _ _ h2
  have hext : ExtremalPath X (p1.comp p2) := by
    rw [← dist_eq_iff_extremal, Quiver.Path.length_comp, hp1, hp2, ← List.length_append,
      List.take_append_drop]
    exact hd
  obtain ⟨e1, e2⟩ := extremalPath_comp X hext
  exact ⟨s, t, v, hs, ht, ⟨h1, by rw [← hp1]; exact (dist_eq_iff_extremal X p1).mpr e1⟩,
    ⟨h2, by rw [← hp2]; exact (dist_eq_iff_extremal X p2).mpr e2⟩⟩

/-! ### The class-level length -/

theorem geodLen?_eq_some_length (X : XDPKind) {n ℓ r : ℕ} (M : Rep n ℓ r) :
    ∃ h : ℕ, geodLen? X (Quotient.mk (isoSetoid n ℓ r) M) = some h ∧
      (∀ P, IsXDPGeodesic M.1 X P → P.length = h) ∧
      ∃ s t : MapVertex M.1, IsSourceV M.1 s ∧ IsSinkV M.1 t ∧
        X.dist s t = (((h : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨h, hex, hall, hdist⟩ := exists_geodLength M.2.1 X
  refine ⟨h, (geodLen?_eq_some_iff X M h).mpr ⟨hex, fun k ⟨P, hP, hk⟩ => ?_⟩, hall, hdist⟩
  rw [← hk]
  exact hall P hP

theorem geodLen?_isSome (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : (geodLen? X c).isSome := by
  induction c using Quotient.inductionOn with
  | _ M =>
    obtain ⟨h, hh, -⟩ := geodLen?_eq_some_length X M
    rw [hh]; rfl

end CutGlue

end BipolarBusemann
