module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodDict
public import BipolarBusemann.Internal.Quadrant.FinGeodMain
public import BipolarBusemann.Internal.Quadrant.FinGeodBead
public import BipolarBusemann.Internal.Quadrant.BeadStageMark
public import BipolarBusemann.Internal.Quadrant.BeadFaceSet
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.RegenAdd

/-!
# Bead maps and frames for the glued geodesic (packet G4, part 3)

`BeadMap ζ m` is a bipolar map `KIso` to the stage `m` at a cut time (`exists_beadMap`).  A `Frame`
over a base bead `m0` is a later bead `m > m0` together with the restriction of the base into it,
the image `xv` of the start vertex, the extension `Lx` (image of the base extension), the extreme directed
barrier `R` and the barrier-extreme geodesic `g` (`left = true`: barrier-leftmost geodesic with the
rightmost barrier).  `frame_prefix` states that the edge-id lists of the geodesics of two frames are
prefixes of each other (consistency, S36.7).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

/-- `m + 1` is an `A ∩ B` time. -/
def IsCut (ζ : ℕ → Step) (m : ℕ) : Prop := ζ ∈ quadA (m + 1) ∧ ζ ∈ quadB (m + 1)

/-- A bipolar map `KIso` to the stage `m`. -/
structure BeadMap (ζ : ℕ → Step) (m : ℕ) where
  N : ℕ
  M : DirectedMapWithMissing (Fin N)
  hb : IsBipolar M
  K : KIso (stageN ζ m) M

theorem exists_beadMap {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) : Nonempty (BeadMap ζ m) := by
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
  obtain ⟨M', K, -⟩ := exists_marked_rep hL hA (ℓ := ((ZwalkN ζ m).1 + 1).toNat) rfl
    (r := (1 - (ZwalkN ζ m).2).toNat) rfl ho
  exact ⟨⟨_, M'.1, M'.2.1, K⟩⟩

variable {ζ : ℕ → Step}

/-- The edge id of a dart of a bead map. -/
def eid {m : ℕ} {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (K : KIso (stageN ζ m) M) (d : Fin N) : ℕ :=
  (K.e d).1 / 2

theorem exists_vertex_vid (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M) (K : KIso (stageN ζ m) M)
    {x : ℕ} (hx : x < (stageN ζ m).nv) :
    ∃ v : MapVertex M, vid (KState.good_stageN ζ m) K v = x := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hs := KState.good_stageN ζ m
  by_cases h0 : x = 0
  · obtain ⟨s, hs0⟩ := hb.exists_source
    exact ⟨s, by rw [h0]; exact (isSourceV_iff_vid hL hA K s).mp hs0.1⟩
  · obtain ⟨e, he, hh⟩ := hin x hx h0
    obtain ⟨d, hd, hde⟩ := dart_of_edge K he (hpres e he).1
    obtain ⟨e', hk, he', hm', h3, h4⟩ := dart_edge hs K hd
    have hee : e' = e := by omega
    subst hee
    exact ⟨dartHeadVertex M d, by rw [h4, hh]⟩

/-- Vertex ids are preserved by the restriction of a bead into a later bead. -/
theorem vid_vmap_bead (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m1 m2 : ℕ} (hk : m1 ≤ m2)
    (hA1 : ζ ∈ quadA (m1 + 1)) {N1 N2 : ℕ} {M1 : DirectedMapWithMissing (Fin N1)}
    {M2 : DirectedMapWithMissing (Fin N2)} (K1 : KIso (stageN ζ m1) M1) (K2 : KIso (stageN ζ m2) M2)
    {ι : Fin N1 ↪ Fin N2} (hR : IsRestriction M2 M1 ι) (hid : ∀ x, (K2.e (ι x)).1 = (K1.e x).1)
    (v : MapVertex M1) :
    vid (KState.good_stageN ζ m2) K2 (vmap hR v) = vid (KState.good_stageN ζ m1) K1 v := by
  have hEm : (stageN ζ m1).E.length = m1 + 1 := E_length_at_cut hL hA1
  have hvt : ∀ x, (stageN ζ m2).vt (K1.e x).1 = (stageN ζ m1).vt (K1.e x).1 := by
    intro x
    have hd := (K1.e x).2
    have he : (K1.e x).1 / 2 < (stageN ζ m1).E.length := by omega
    obtain ⟨-, h2, h3, -⟩ := stageN_edge_old ζ hk he
    unfold KState.vt
    split_ifs
    · exact h2
    · exact h3
  exact vid_vmap hR (KState.good_stageN ζ m2) (KState.good_stageN ζ m1) K2 K1 hid hvt v

/-- The barrier of the q-most geodesic: the rightmost (for `left`) or leftmost directed path. -/
def ExtPath {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (left : Bool) (x t : MapVertex M)
    (Lx R : List (Fin N)) : Prop :=
  match left with
  | true => IsRightmostDirected M x t Lx R
  | false => IsLeftmostDirected M x t Lx R

/-- The barrier-leftmost (`left`) or barrier-rightmost XDP geodesic. -/
def BarGeod {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (left : Bool)
    (x t : MapVertex M) (Lx R g : List (Fin N)) : Prop :=
  match left with
  | true => IsBarrierLeftmost M X x t Lx R g
  | false => IsBarrierRightmost M X x t Lx R g

section Fin

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {s x t : MapVertex M} {Lx : List (Fin N)}

theorem exists_extPath (hB : IsBipolar M) (left : Bool) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hLx : IsDartPathFromTo M s x Lx) : ∃ R, ExtPath M left x t Lx R := by
  cases left
  · exact exists_leftmostDirected hB hs ht hLx
  · exact exists_rightmostDirected hB hs ht hLx

theorem exists_barGeod (hB : IsBipolar M) (X : XDPKind) (left : Bool) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {R : List (Fin N)}
    (hR : ExtPath M left x t Lx R) : ∃ g, BarGeod M X left x t Lx R g := by
  cases left
  · exact (exists_unique_barrierRightmost hB X hs ht hLx hR).exists
  · exact (exists_unique_barrierLeftmost hB X hs ht hLx hR).exists

end Fin

/-- The base bead containing the start vertex `x`: a bead map, the vertex, a source and an extension. -/
structure Base (ζ : ℕ → Step) (x m0 : ℕ) where
  bm : BeadMap ζ m0
  xv : MapVertex bm.M
  hxv : vid (KState.good_stageN ζ m0) bm.K xv = x
  s : MapVertex bm.M
  hs : IsSourceV bm.M s
  Lx : List (Fin bm.N)
  hLx : IsDartPathFromTo bm.M s xv Lx

theorem exists_base (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m0 x : ℕ} (hA : ζ ∈ quadA (m0 + 1))
    (hx : x < (stageN ζ m0).nv) : Nonempty (Base ζ x m0) := by
  obtain ⟨bm⟩ := exists_beadMap hL hA
  obtain ⟨xv, hxv⟩ := exists_vertex_vid hL hA bm.hb bm.K hx
  obtain ⟨s, hs⟩ := bm.hb.exists_source
  obtain ⟨Lx, hLx⟩ := exists_extension bm.hb hs.1 xv
  exact ⟨⟨bm, xv, hxv, s, hs.1, Lx, hLx⟩⟩

/-- A later bead with the restriction of the base into it, the barrier `R` and the barrier-extreme
geodesic `g` from the image of the start vertex. -/
structure Frame {x m0 : ℕ} (b : Base ζ x m0) (X : XDPKind) (left : Bool) (m : ℕ) where
  bm : BeadMap ζ m
  ι : Fin b.bm.N ↪ Fin bm.N
  hR : IsRestriction bm.M b.bm.M ι
  hlink : RestrictLink hR
  hid : ∀ a, (bm.K.e (ι a)).1 = (b.bm.K.e a).1
  t : MapVertex bm.M
  ht : IsSinkV bm.M t
  R : List (Fin bm.N)
  g : List (Fin bm.N)
  hRext : ExtPath bm.M left (vmap hR b.xv) t (b.Lx.map ι) R
  hg : BarGeod bm.M X left (vmap hR b.xv) t (b.Lx.map ι) R g

/-- The edge ids of the geodesic of a frame. -/
def Frame.eids {x m0 : ℕ} {b : Base ζ x m0} {X : XDPKind} {left : Bool} {m : ℕ}
    (F : Frame b X left m) : List ℕ := F.g.map (eid F.bm.K)

theorem exists_frame (hg : BeadGood ζ) {x m0 : ℕ} (b : Base ζ x m0) (hc0 : IsCut ζ m0)
    (X : XDPKind) (left : Bool) {m : ℕ} (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) :
    Nonempty (Frame b X left m) := by
  obtain ⟨bm⟩ := exists_beadMap hg.1 hc.1
  obtain ⟨ι, hR, hlink, hid⟩ := beadRestrictLink hg hm hc0.1 hc0.2 hc.1 hc.2 b.bm.K bm.K b.bm.hb bm.hb
  have hs' : IsSourceV bm.M (vmap hR b.s) := hlink.src _ b.hs
  obtain ⟨t, ht, -⟩ := bm.hb.exists_sink
  have hLx' := lift_dartPath hR b.hLx
  obtain ⟨R, hRe⟩ := exists_extPath bm.hb left hs' ht hLx'
  obtain ⟨g, hgg⟩ := exists_barGeod bm.hb X left hs' ht hLx' hRe
  exact ⟨⟨bm, ι, hR, hlink, hid, t, ht, R, g, hRe, hgg⟩⟩

/-- **Consistency (S36.7) for the frames of a base**: the edge-id list of the geodesic of an earlier
frame is a prefix of that of a later one. -/
theorem frame_prefix (hg : BeadGood ζ) {x m0 : ℕ} (b : Base ζ x m0) (hc0 : IsCut ζ m0)
    (X : XDPKind) (left : Bool) {m1 m2 : ℕ} (hm1 : m0 + 1 ≤ m1) (hc1 : IsCut ζ m1)
    (hm12 : m1 + 1 ≤ m2) (hc2 : IsCut ζ m2) (F1 : Frame b X left m1) (F2 : Frame b X left m2) :
    ∃ k, F2.eids = F1.eids ++ k ∧ k ≠ [] := by
  have hL := hg.1
  obtain ⟨ι', hR', hlink', hid'⟩ := beadRestrictLink hg hm12 hc1.1 hc1.2 hc2.1 hc2.2 F1.bm.K F2.bm.K
    F1.bm.hb F2.bm.hb
  -- the composite embedding
  have hcomp : ∀ a, ι' (F1.ι a) = F2.ι a := by
    intro a
    apply F2.bm.K.e.injective
    apply Subtype.ext
    rw [hid', F1.hid, F2.hid]
  have hvx : vmap hR' (vmap F1.hR b.xv) = vmap F2.hR b.xv := by
    apply vid_inj (KState.good_stageN ζ m2) F2.bm.K
    rw [vid_vmap_bead hL (by omega) hc1.1 F1.bm.K F2.bm.K hR' hid',
      vid_vmap_bead hL (by omega) hc0.1 b.bm.K F1.bm.K F1.hR F1.hid,
      ← vid_vmap_bead hL (by omega) hc0.1 b.bm.K F2.bm.K F2.hR F2.hid]
  have hLx : (b.Lx.map F1.ι).map ι' = b.Lx.map F2.ι := by
    rw [List.map_map]
    congr 1
    funext a
    exact hcomp a
  have hs1 : IsSourceV F1.bm.M (vmap F1.hR b.s) := F1.hlink.src _ b.hs
  have hLx1 := lift_dartPath F1.hR b.hLx
  obtain ⟨a₀', ha₀'⟩ := exists_srcRef F1.bm.hb hs1 F1.ht
  have ha₀ := hlink'.corner _ _ hs1 ha₀'
  have hRM : ExtPath F2.bm.M left (vmap hR' (vmap F1.hR b.xv)) F2.t ((b.Lx.map F1.ι).map ι') F2.R := by
    rw [hvx, hLx]; exact F2.hRext
  have hgM : BarGeod F2.bm.M X left (vmap hR' (vmap F1.hR b.xv)) F2.t ((b.Lx.map F1.ι).map ι') F2.R F2.g := by
    rw [hvx, hLx]; exact F2.hg
  have key : ∃ k, F2.g = F1.g.map ι' ++ k ∧ IsDartGeodesic F2.bm.M X (vmap hR' F1.t) F2.t k := by
    cases left
    · obtain ⟨k, hk, hkg⟩ := barrierRightmost_consistency hlink' X hs1 F1.ht F2.ht hLx1 ha₀ ha₀'
        hRM F1.hRext hgM F1.hg
      exact ⟨k, hk, hkg⟩
    · obtain ⟨k, hk, hkg⟩ := barrierLeftmost_consistency hlink' X hs1 F1.ht F2.ht hLx1 ha₀ ha₀'
        hRM F1.hRext hgM F1.hg
      exact ⟨k, hk, hkg⟩
  obtain ⟨k, hk, hkg⟩ := key
  have hne : k ≠ [] := by
    rintro rfl
    have hteq : vmap hR' F1.t = F2.t := hkg.1.2.2.2 rfl
    have h1 := (isSinkV_iff_vid hL hc1.1 F1.bm.K F1.t).mp F1.ht
    have h2 := (isSinkV_iff_vid hL hc2.1 F2.bm.K F2.t).mp F2.ht
    have h3 := vid_vmap_bead hL (by omega) hc1.1 F1.bm.K F2.bm.K hR' hid' F1.t
    rw [hteq, h2, h1] at h3
    have h4 := nv_le_endId_of_later hL hc1.1 hc1.2 hc2.1 hm12
    obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hL hc1.1
    omega
  refine ⟨k.map (eid F2.bm.K), ?_, by simpa using hne⟩
  unfold Frame.eids
  rw [hk, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp, eid, hid']

end BipolarBusemann.Internal.Quadrant

end
