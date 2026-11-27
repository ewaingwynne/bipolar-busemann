module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodGreedy
public import BipolarBusemann.Internal.CutGlue.PiecesVmap

/-!
# Dart paths and geodesics under a restriction (packet G3, part 5a)

For `IsRestriction M M' ι`:

* `isDartGeodesic_iff`: a dart path is an XDP geodesic iff it is extremal among the dart paths with
  the same endpoints (a combinatorial form of `XDPKind.dist`);
* `lift_dartPath`, `dartPath_of_map`: dart paths of `M'` and the paths `P.map ι` of `M`;
* `isDartGeodesic_map_iff`: when every dart path of `M` between the images of `u` and `v` lies in
  the range of `ι`, the geodesics of `M'` from `u` to `v` are exactly the preimages of the
  geodesics of `M` between the images.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- `a` is at least as extreme as `b`: `b ≤ a` for the longest, `a ≤ b` for the shortest distance. -/
def ExtLe : XDPKind → ℕ → ℕ → Prop
  | .ldp, a, b => b ≤ a
  | .sdp, a, b => a ≤ b

theorem isDartGeodesic_iff {X : XDPKind} {s t : MapVertex M} {P : List (Fin N)} :
    IsDartGeodesic M X s t P ↔
      IsDartPathFromTo M s t P ∧ ∀ Q, IsDartPathFromTo M s t Q → ExtLe X P.length Q.length := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun Q hQ => ?_⟩
    obtain ⟨p, hpl⟩ := exists_path_of_dartPath P s t hp
    obtain ⟨q, hql⟩ := exists_path_of_dartPath Q s t hQ
    have hext : ExtremalPath X p := by
      rw [← dist_eq_iff_extremal, hpl]; exact hd
    cases X
    · exact hql ▸ hpl ▸ (hext q : q.length ≤ p.length)
    · exact hql ▸ hpl ▸ (hext q : p.length ≤ q.length)
  · rintro ⟨hp, hQ⟩
    refine ⟨hp, ?_⟩
    obtain ⟨p, hpl⟩ := exists_path_of_dartPath P s t hp
    rw [← hpl]
    refine (dist_eq_iff_extremal X p).mpr ?_
    cases X
    · intro q
      obtain ⟨Q, hQp, hQl⟩ := exists_dartPath_of_path q
      have := hQ Q hQp
      simpa [ExtLe, hQl, hpl] using this
    · intro q
      obtain ⟨Q, hQp, hQl⟩ := exists_dartPath_of_path q
      have := hQ Q hQp
      simpa [ExtLe, hQl, hpl] using this

section Restr

variable {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}

theorem lift_dartPath (hR : IsRestriction M M' ι) {u v : MapVertex M'} {P : List (Fin N')}
    (h : IsDartPathFromTo M' u v P) :
    IsDartPathFromTo M (vmap hR u) (vmap hR v) (P.map ι) := by
  obtain ⟨⟨hpres, hch⟩, hh, hl, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact ⟨fun hm => (hpres d' hd').1 ((hR.2.2.1 d').mpr hm), (hR.2.2.2 d').mp (hpres d' hd').2⟩
  · rw [List.isChain_map]
    refine hch.imp fun a b hab => ?_
    rw [← hR.1]
    exact restr_sameCycle_of hR hab
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hd)
    rw [← vmap_tail]
    have := hh d' (by
      cases P with
      | nil => simp at hd'
      | cons a l => simpa using hd)
    rw [this]
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
    rw [← vmap_head]
    have := hl d' (by
      rcases List.eq_nil_or_concat P with rfl | ⟨L, b, rfl⟩
      · simp at hd'
      · simpa using hd)
    rw [this]
  · intro hnil
    have : P = [] := by simpa using hnil
    rw [hn this]

theorem dartPath_of_map (hR : IsRestriction M M' ι) {u v : MapVertex M'} {P : List (Fin N')}
    (h : IsDartPathFromTo M (vmap hR u) (vmap hR v) (P.map ι)) : IsDartPathFromTo M' u v P := by
  obtain ⟨⟨hpres, hch⟩, hh, hl, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    have := hpres (ι d) (List.mem_map_of_mem hd)
    exact ⟨fun hm => this.1 ((hR.2.2.1 d).mp hm), (hR.2.2.2 d).mpr this.2⟩
  · rw [List.isChain_map] at hch
    refine hch.imp fun a b hab => ?_
    rw [← hR.1] at hab
    exact restr_sameCycle_of' hR hab
  · intro d hd
    have := hh (ι d) (by
      cases P with
      | nil => simp at hd
      | cons a l => simpa using hd)
    apply vmap_injective hR
    rw [vmap_tail]; exact this
  · intro d hd
    have := hl (ι d) (by
      rcases List.eq_nil_or_concat P with rfl | ⟨L, b, rfl⟩
      · simp at hd
      · simpa using hd)
    apply vmap_injective hR
    rw [vmap_head]; exact this
  · intro hnil
    have : P.map ι = [] := by simp [hnil]
    exact vmap_injective hR (hn this)

/-- Every list of darts in the range of `ι` is the image of a list of `M'`. -/
theorem exists_map_of_subset_range (ι : Fin N' ↪ Fin N) :
    ∀ P : List (Fin N), (∀ d ∈ P, d ∈ Set.range ι) → ∃ P' : List (Fin N'), P'.map ι = P
  | [], _ => ⟨[], rfl⟩
  | d :: P, h => by
    obtain ⟨d', hd'⟩ := h d (by simp)
    obtain ⟨P', hP'⟩ := exists_map_of_subset_range ι P (fun e he => h e (by simp [he]))
    exact ⟨d' :: P', by simp [hd', hP']⟩

/-- Geodesics of the restriction are the preimages of the geodesics of `M`, provided every dart
path of `M` between the images lies in the range of `ι`. -/
theorem isDartGeodesic_map_iff (hR : IsRestriction M M' ι) (X : XDPKind) {u v : MapVertex M'}
    (hclosed : ∀ g, IsDartPathFromTo M (vmap hR u) (vmap hR v) g → ∀ d ∈ g, d ∈ Set.range ι)
    {P : List (Fin N')} :
    IsDartGeodesic M' X u v P ↔ IsDartGeodesic M X (vmap hR u) (vmap hR v) (P.map ι) := by
  rw [isDartGeodesic_iff, isDartGeodesic_iff]
  constructor
  · rintro ⟨hp, hQ⟩
    refine ⟨lift_dartPath hR hp, fun Q hQp => ?_⟩
    obtain ⟨Q', rfl⟩ := exists_map_of_subset_range ι Q (hclosed Q hQp)
    simpa using hQ Q' (dartPath_of_map hR hQp)
  · rintro ⟨hp, hQ⟩
    refine ⟨dartPath_of_map hR hp, fun Q hQp => ?_⟩
    simpa using hQ (Q.map ι) (lift_dartPath hR hQp)

end Restr

end FinGeod

end BipolarBusemann

end
