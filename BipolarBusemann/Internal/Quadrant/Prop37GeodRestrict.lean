/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37GeodBase
public import BipolarBusemann.Internal.Quadrant.Prop37Prod
public import BipolarBusemann.Internal.CutGlue.PartsSome
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Frozen.Quadrant.qGeod
public import BipolarBusemann.Frozen.Quadrant.qGeodFrom
public import BipolarBusemann.Frozen.Infinite.xk

/-!
# Prop 3.7, geometry, step 2: restriction of `P̂` to the finite map `M̂(T_{m_k})` (packet G5b; S37.5)

* `clsAll_eq_of_kiso`: the class `clsAll u` of a past word `u` of length `m + 1` is the class of any
  representative `M'` that is `KIso` to the stage `m` (uniqueness of the class, `kreps_unique`);
* `qGeod_restrict_bead`: for a good sample path, a cut stage `m` and a representative `M'` of the bead
  `M̂(T)`, `T = m + 1`, the q-most geodesic `qGeod left X ζ 0 = some p` is such that its first
  `h = geodLen? X [M'] = |g|` edges are the edges of the leftmost (`left`) or rightmost XDP geodesic `g`
  of `M'`, and these are all the edges of `p` with id `< T`;
* `qGeod_restrict_past`: the same statement for the past map `M̂(T_{m_k}) = KMSW(Ẑ|[0, T_{m_k} - 1])`
  of `F_k`: with `T_{m_k} = m + 1`, `clsAll (qPast ζ k) = some ⟨T, ℓ, r, [M']⟩`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The leftmost (`left = true`) or rightmost XDP geodesic of a map. -/
def IsQGeodesicFin {N : ℕ} (left : Bool) (M : DirectedMapWithMissing (Fin N)) (X : XDPKind)
    (g : List (Fin N)) : Prop :=
  if left then IsLeftmostGeodesic M X g else IsRightmostGeodesic M X g

theorem xk_zero_p37 (ζ : ℕ → Step) : xk ζ 0 = some (endId ζ 0 false) := by
  unfold xk
  simp only [lt_self_iff_false, if_false, neg_zero, Int.toNat_zero]
  unfold xWest
  have hW : WestOut ζ 0 := ⟨_, by simp [westVtx], ⟨0, rfl⟩⟩
  have hex : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = 0 := ⟨0, hW, Nat.count_zero _⟩
  rw [dif_pos hex]
  have hc : hex.choose = 0 :=
    Nat.count_injective (p := WestOut ζ) hex.choose_spec.1 hW
      (hex.choose_spec.2.trans (Nat.count_zero _).symm)
  rw [hc]; simp [westVtx]

/-- `qGeod` from the vertex `0`, from the unique q-most geodesic. -/
theorem qGeod_eq_some_of_qmost (X : XDPKind) (left : Bool) {p : ℕ → ℕ}
    (hp : IsQMostGeodesicHP left X ζ 0 p) (huniq : ∀ p', IsQMostGeodesicHP left X ζ 0 p' → p' = p) :
    qGeod left X ζ 0 = some p := by
  have hex : ∃! p, IsQMostGeodesic left X ζ 0 p := ⟨p, hp, huniq⟩
  unfold qGeod
  rw [xk_zero_p37, endId_zero_false]
  simp only [Option.bind_some]
  unfold qGeodFrom
  rw [dif_pos hex]
  congr 1
  exact (hex.choose_spec.2 p hp).symm

theorem seg_succ_dropLast (ζ : ℕ → Step) (m : ℕ) :
    (Regen.seg ζ 0 (m + 1)).dropLast = (List.range m).map ζ := by
  unfold Regen.seg
  simp only [zero_add, Nat.sub_zero]
  rw [List.range_succ, List.map_append]
  simp

theorem runSteps_seg_succ_dropLast (ζ : ℕ → Step) (m : ℕ) :
    runSteps (Regen.seg ζ 0 (m + 1)).dropLast = stageN ζ m := by
  rw [seg_succ_dropLast, stageN_eq_runSteps]

/-- The class of a past word is that of any representative `KIso` to the stage. -/
theorem clsAll_eq_of_kiso {u : List Step} {m ℓ r : ℕ} (hlen : u.length = m + 1)
    (hℓ : (wordVec u).1.toNat = ℓ) (hr : (-(wordVec u).2).toNat = r)
    (hdrop : runSteps u.dropLast = stageN ζ m) (M' : Rep (m + 1) ℓ r) (K : KIso (stageN ζ m) M'.1) :
    clsAll u = some ⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ := by
  have hx0 : (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ : MAll).1 = u.length ∧
      (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ : MAll).2.1 = (wordVec u).1.toNat ∧
      (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ : MAll).2.2.1 =
        (-(wordVec u).2).toNat ∧
      KReps (runSteps u.dropLast)
        (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩ : MAll).2.2.2 := by
    refine ⟨hlen.symm, hℓ.symm, hr.symm, ?_⟩
    rw [hdrop]
    exact ⟨M', rfl, ⟨K⟩⟩
  have hex : ∃! x : MAll, x.1 = u.length ∧ x.2.1 = (wordVec u).1.toNat ∧
      x.2.2.1 = (-(wordVec u).2).toNat ∧ KReps (runSteps u.dropLast) x.2.2.2 := by
    refine ⟨⟨m + 1, ℓ, r, Quotient.mk (isoSetoid (m + 1) ℓ r) M'⟩, hx0, ?_⟩
    rintro ⟨n', ℓ', r', c'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    rw [hlen] at h1
    rw [hℓ] at h2
    rw [hr] at h3
    subst h1 h2 h3
    rw [hdrop] at h4
    have := Thm25.kreps_unique (KState.good_stageN ζ m) h4 (⟨M', rfl, ⟨K⟩⟩ : KReps (stageN ζ m) _)
    rw [this]
  unfold clsAll
  rw [dif_pos hex]
  congr 1
  exact (hex.choose_spec.2 _ hx0).symm

/-- A representative of the bead with a `KIso` to the stage (any cut stage). -/
theorem exists_rep_stage (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) :
    ∃ (M' : Rep (m + 1) (((ZwalkN ζ m).1 + 1).toNat) ((1 - (ZwalkN ζ m).2).toNat)),
      Nonempty (KIso (stageN ζ m) M'.1) := by
  obtain ⟨hz, hUR, hLL, -⟩ := lemma_3_8_second hL hA
  have hUL : (stageN ζ m).UL ≠ [] := by
    intro h
    have := UL_length_stageN hL m
    rw [h] at this
    have := hL m
    simp at *
    omega
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hUL
  have ho : 2 * a ∈ (stageN ζ m).outerCycle :=
    (outer_mem_of_nil hUR hLL).mpr (Or.inl ⟨a, ha, rfl⟩)
  obtain ⟨M', K, -⟩ := exists_marked_rep hL hA rfl rfl ho
  exact ⟨M', ⟨K⟩⟩

/-- A dart geodesic of a bipolar map between its source and sink is an XDP geodesic, and conversely. -/
theorem isXDPGeodesic_iff_dart_p37 {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M)
    {s t : MapVertex M} (hs : IsSourceV M s) (ht : IsSinkV M t) (X : XDPKind) (Q : List (Fin N)) :
    IsXDPGeodesic M X Q ↔ IsDartGeodesic M X s t Q := by
  obtain ⟨s0, -, hs0⟩ := hb.exists_source
  obtain ⟨t0, -, ht0⟩ := hb.exists_sink
  constructor
  · rintro ⟨s', t', hs', ht', hp, hd⟩
    have e1 : s' = s := (hs0 s' hs').trans (hs0 s hs).symm
    have e2 : t' = t := (ht0 t' ht').trans (ht0 t ht).symm
    subst e1 e2
    exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨s, t, hs, ht, hp, hd⟩

/-- **Restriction of the q-most geodesic to a bead.** -/
theorem qGeod_restrict_bead (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {m : ℕ} (hc : IsCut ζ m)
    {ℓ r : ℕ} (M' : Rep (m + 1) ℓ r) (K : KIso (stageN ζ m) M'.1) :
    ∃ (p : ℕ → ℕ) (s t : MapVertex M'.1) (g : List (Fin (2 * (m + 1)))),
      qGeod left X ζ 0 = some p ∧ IsSourceV M'.1 s ∧ IsSinkV M'.1 t ∧
      IsDartGeodesic M'.1 X s t g ∧ IsQGeodesicFin left M'.1 X g ∧
      geodLen? X (Quotient.mk (isoSetoid (m + 1) ℓ r) M') = some g.length ∧
      g.map (eid K) = (List.range g.length).map p ∧ ∀ i, p i < m + 1 → i < g.length := by
  obtain ⟨p, s, t, g, hq, hs, ht, hgeo, hside, hmap, hlt⟩ := bead_geodesic hg X left hc M'.2.1 K
  have hBL := barrierLink_of_good hg X left
  have hu := exists_unique_qmost_of_barrierLink hg X left hBL 0
  have hqg : qGeod left X ζ 0 = some p :=
    qGeod_eq_some_of_qmost X left hq (fun p' hp' => hu.unique hp' hq)
  have hxdp : IsXDPGeodesic M'.1 X g := ⟨s, t, hs, ht, hgeo.1, hgeo.2⟩
  refine ⟨p, s, t, g, hqg, hs, ht, hgeo, ?_, ?_, hmap, hlt⟩
  · unfold IsQGeodesicFin
    cases left
    · refine ⟨hxdp, fun Q hQ d hd => hside Q ((isXDPGeodesic_iff_dart_p37 M'.2.1 hs ht X Q).mp hQ) d hd⟩
    · refine ⟨hxdp, fun Q hQ d hd => hside Q ((isXDPGeodesic_iff_dart_p37 M'.2.1 hs ht X Q).mp hQ) d hd⟩
  · obtain ⟨h, hh, hall, -⟩ := geodLen?_eq_some_length X M'
    rw [hh, hall g hxdp]

/-- **Restriction of `P̂` to the past map `M̂(T_{m_k})`.**  If `qT ζ k = m + 1` is a cut time of a good
sample path and `M'` is a representative of the stage `m` then `clsAll (qPast ζ k)` is the class of `M'`,
and `qGeod left X ζ 0` restricts to the leftmost (`left`) or rightmost XDP geodesic of `M'`. -/
theorem qGeod_restrict_past (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {k m : ℕ}
    (hT : qT ζ k = m + 1) (hc : IsCut ζ m)
    (M' : Rep (m + 1) (((ZwalkN ζ m).1 + 1).toNat) ((1 - (ZwalkN ζ m).2).toNat))
    (K : KIso (stageN ζ m) M'.1) :
    clsAll (qPast ζ k) = some ⟨m + 1, ((ZwalkN ζ m).1 + 1).toNat, (1 - (ZwalkN ζ m).2).toNat,
        Quotient.mk (isoSetoid _ _ _) M'⟩ ∧
      ∃ (p : ℕ → ℕ) (s t : MapVertex M'.1) (g : List (Fin (2 * (m + 1)))),
      qGeod left X ζ 0 = some p ∧ IsSourceV M'.1 s ∧ IsSinkV M'.1 t ∧
      IsDartGeodesic M'.1 X s t g ∧ IsQGeodesicFin left M'.1 X g ∧
      geodLen? X (Quotient.mk (isoSetoid _ _ _) M') = some g.length ∧
      g.map (eid K) = (List.range g.length).map p ∧ ∀ i, p i < m + 1 → i < g.length := by
  refine ⟨?_, qGeod_restrict_bead hg X left hc M' K⟩
  have hz := (lemma_3_8_second hg.1 hc.1).1
  have hlen : (qPast ζ k).length = m + 1 := by
    unfold qPast; rw [Regen.length_seg, hT]; omega
  have hpast : qPast ζ k = Regen.seg ζ 0 (m + 1) := by unfold qPast; rw [hT]
  have hv : wordVec (qPast ζ k) = ZwalkN ζ (m + 1) := by rw [wordVec_qPast ζ k, hT]
  have hv' : ZwalkN ζ (m + 1) = ZwalkN ζ m + (1, -1) := ZwalkN_succ_east hz
  have hL := hg.1 m
  rw [hpast]
  refine clsAll_eq_of_kiso (by rw [Regen.length_seg]; omega) ?_ ?_ (runSteps_seg_succ_dropLast ζ m) M' K
  · rw [← hpast, hv, hv']
    simp only [Prod.fst_add]
  · rw [← hpast, hv, hv']
    simp only [Prod.snd_add]
    congr 1; omega

end BipolarBusemann.Internal.Quadrant

end
