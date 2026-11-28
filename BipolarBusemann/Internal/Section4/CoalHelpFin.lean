module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeftMain
public import BipolarBusemann.Internal.Quadrant.InfGeodPrefix

/-!
# Deterministic helpers for coalescence (packet B8a-1), part 2: finite bead lemmas

Finite-map ingredients of `qmost_suffix_quad`:

* `barGeod_drop`: a suffix of a barrier-extreme geodesic of a bead map, started at an interior vertex
  `y`, is the barrier-extreme geodesic from `y` for the extension `Lx ++ g1` and any extreme directed
  path `R'` from `y`;
* `eid_inj_of_tail`, `eq_of_map_eid_eq`: the edge id is injective on forward darts;
* `barrierLink_all`: the barrier link holds for every good sample path (both values of `left`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

section Fin

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- Concatenation of a geodesic from `x` to `y` and a geodesic from `y` to `t`, when `x`-to-`t`
has the same length, is a geodesic. -/
theorem dartGeodesic_append_split {X : XDPKind} {x y t : MapVertex M} {g1 g2 k : List (Fin N)}
    (hg : IsDartGeodesic M X x t (g1 ++ g2)) (h1 : IsDartPathFromTo M x y g1)
    (h2 : IsDartGeodesic M X y t g2) (hk : IsDartGeodesic M X y t k) :
    IsDartGeodesic M X x t (g1 ++ k) := by
  refine ⟨(isDartPathFromTo_append_iff x t g1 k).mpr ⟨y, h1, hk.1⟩, ?_⟩
  have hl : k.length = g2.length := dnat_inj (hk.2.symm.trans h2.2)
  rw [hg.2]
  simp [List.length_append, hl]

/-- The suffix of a barrier-extreme geodesic is the barrier-extreme geodesic from the middle vertex,
for the extension `Lx ++ g1`. -/
theorem barGeod_drop (X : XDPKind) (left : Bool) {x y t : MapVertex M} {Lx R g1 g2 R' : List (Fin N)}
    (hb : BarGeod M X left x t Lx R (g1 ++ g2)) (h1 : IsDartPathFromTo M x y g1)
    (h2 : IsDartPathFromTo M y t g2) (hR' : ExtPath M left y t (Lx ++ g1) R') :
    BarGeod M X left y t (Lx ++ g1) R' g2 := by
  have hgeo : IsDartGeodesic M X x t (g1 ++ g2) := by
    cases left
    · exact hb.1
    · exact hb.1
  obtain ⟨v, hgA, hgB⟩ := dartGeodesic_split hgeo
  have hv : v = y := isDartPathFromTo_endpoint hgA.1 h1
  subst hv
  cases left
  · refine ⟨hgB, fun k hk d hd => ?_⟩
    have hcat := dartGeodesic_append_split hgeo h1 hgB hk
    have := hb.2 (g1 ++ k) hcat d (by simpa [List.append_assoc] using hd)
    exact ⟨by simpa [List.append_assoc] using this.1, hR'.2 k hk.1 d hd⟩
  · refine ⟨hgB, fun k hk d hd => ?_⟩
    have hcat := dartGeodesic_append_split hgeo h1 hgB hk
    have := hb.2 (g1 ++ k) hcat d (by simpa [List.append_assoc] using hd)
    exact ⟨by simpa [List.append_assoc] using this.1, hR'.2 k hk.1 d hd⟩

end Fin

section Eid

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The edge id is injective on forward darts. -/
theorem eid_inj_of_tail (K : KIso (stageN ζ m) M) {d d' : Fin N} (hd : M.tail d) (hd' : M.tail d')
    (h : eid K d = eid K d') : d = d' := by
  obtain ⟨e, he, -⟩ := dart_edge (KState.good_stageN ζ m) K hd
  obtain ⟨e', he', -⟩ := dart_edge (KState.good_stageN ζ m) K hd'
  have h1 : (K.e d).1 = (K.e d').1 := by
    unfold eid at h
    omega
  exact K.e.injective (Subtype.ext h1)

/-- Two lists of forward darts with the same edge ids are equal. -/
theorem eq_of_map_eid_eq (K : KIso (stageN ζ m) M) {l l' : List (Fin N)}
    (hl : ∀ d ∈ l, M.tail d) (hl' : ∀ d ∈ l', M.tail d) (h : l.map (eid K) = l'.map (eid K)) :
    l = l' := by
  have hlen : l.length = l'.length := by simpa using congrArg List.length h
  apply List.ext_getElem hlen
  intro i h1 h2
  have := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at this
  exact eid_inj_of_tail K (hl _ (List.getElem_mem h1)) (hl' _ (List.getElem_mem h2)) this

end Eid

/-- The barrier link holds for every good sample path, for both values of `left`. -/
theorem barrierLink_all {ζ : ℕ → Step} (hg : BeadGood ζ) (X : XDPKind) (left : Bool) :
    BarrierLink ζ X left := by
  cases left
  · exact barrierLink_of_localOut hg X false (localOut_false hg X)
  · exact barrierLink_of_localOut hg X true (localOut_true hg X)

end BipolarBusemann.Internal.Section4

end
