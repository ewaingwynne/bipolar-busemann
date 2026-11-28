module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalHelp
public import BipolarBusemann.Internal.Section4.CoalHelpFin
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeftMain
public import BipolarBusemann.Internal.Quadrant.InfGeodPrefix

/-!
# Deterministic helpers for coalescence (packet B8a-1), part 3: frames of a suffix

For a good sample path `ζ` and an infinite geodesic `p` from `x` that is the glued geodesic of a base `b`
(`exists_infGeodesicHP_prefix`), the suffix `p (i + ·)` is the glued geodesic of the base `suffixBase`
of the middle vertex: its frames over the later cut times are the suffixes of the frames of `b`.

* `isQMostHP_of_prefix`: the glued geodesic of a base is q-most (the first half of
  `exists_unique_qmost_of_barrierLink`, for an arbitrary base);
* `frame_bridge`: the dart list of a frame represents the glued geodesic on the old edges;
* `suffixBase`, `exists_suffixFrameData`: the frame of the suffix base at a later cut, whose geodesic is
  the suffix `F2.g.drop i` of the geodesic of the frame of `b` (finite lemma `barGeod_drop`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

/-- The dart list of a frame represents a geodesic with the prefix property on the old edges. -/
theorem frame_bridge (hg : BeadGood ζ) {X : XDPKind} {left : Bool} {x m0 : ℕ} (b : Base ζ x m0)
    (hc0 : IsCut ζ m0) {m : ℕ} (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) {p : ℕ → ℕ}
    (hp : IsInfGeodesicHP X ζ x p) (hpref : ∀ i (hi : i < F.eids.length), p i = F.eids[i]) :
    F.g.map (eid F.bm.K) = (List.range F.g.length).map p ∧ ∀ i, p i < m + 1 → i < F.g.length := by
  obtain ⟨g', hgeo', -, h2⟩ := path_bridge hg.1 hc.1 hc.2 F.bm.hb F.bm.K X
    (frame_vid hg b hc0 hm hc F) F.ht (frame_ne hg b hc0 hm hc) hp
  have hlen : g'.length = F.g.length := dnat_inj (hgeo'.2.symm.trans (Frame.geod b F).2)
  refine ⟨?_, fun i hi => hlen ▸ h2 i hi⟩
  apply List.ext_getElem (by simp)
  intro i h3 h4
  simp only [List.getElem_map, List.getElem_range]
  have := hpref i (by simpa [Frame.eids] using h4)
  simpa [Frame.eids] using this.symm

/-- The glued geodesic of a base is q-most (the barrier link being given). -/
theorem isQMostHP_of_prefix (hg : BeadGood ζ) (X : XDPKind) (left : Bool) (hBL : BarrierLink ζ X left)
    {x m0 : ℕ} (hc0 : IsCut ζ m0) (b : Base ζ x m0) {p : ℕ → ℕ} (hp : IsInfGeodesicHP X ζ x p)
    (hpref : ∀ m (_ : m0 + 1 ≤ m) (_ : IsCut ζ m) (F : Frame b X left m) (i : ℕ)
      (hi : i < F.eids.length), p i = F.eids[i]) :
    IsQMostGeodesicHP left X ζ x p := by
  have hfr : ∀ n : ℕ, ∃ m, max (m0 + 1) n ≤ m ∧ IsCut ζ m := fun n => exists_cut_ge hg _
  have bridge : ∀ m (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) (p' : ℕ → ℕ),
      IsInfGeodesicHP X ζ x p' → ∃ g', IsDartGeodesic F.bm.M X (vmap F.hR b.xv) F.t g' ∧
        g'.map (eid F.bm.K) = (List.range g'.length).map p' ∧ ∀ i, p' i < m + 1 → i < g'.length :=
    fun m hm hc F p' hp' => path_bridge hg.1 hc.1 hc.2 F.bm.hb F.bm.K X
      (frame_vid hg b hc0 hm hc F) F.ht (frame_ne hg b hc0 hm hc) hp'
  have hPp : ∀ m (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) e, e < m + 1 →
      (e ∈ Set.range p ↔ ∃ d ∈ F.g, eid F.bm.K d = e) := by
    intro m hm hc F
    obtain ⟨h1, h2⟩ := frame_bridge hg b hc0 hm hc F hp (hpref m hm hc F)
    exact range_iff_of_bridge _ h1 h2
  refine ⟨hp, ?_⟩
  intro p' hp' i
  obtain ⟨m, hmge, hc⟩ := hfr (p' i)
  have hm : m0 + 1 ≤ m := le_trans (le_max_left _ _) hmge
  have hpi : p' i < m + 1 := by have := le_trans (le_max_right _ _) hmge; omega
  obtain ⟨F⟩ := exists_frame hg b hc0 X left hm hc
  obtain ⟨g', hgeo', h1, h2⟩ := bridge m hm hc F p' hp'
  have hi := h2 i hpi
  have hd : eid F.bm.K g'[i] = p' i := map_eq_getElem _ h1 i hi
  have hmem : g'[i] ∈ g' := List.getElem_mem hi
  obtain ⟨hn1, hn2⟩ := frame_notin b F hgeo'.1 hmem
  rw [← hd]
  exact (frame_between hg b hc F (Frame.geod b F).1 (hPp m hm hc F)
    (hBL x m0 b hc0 m hm hc F) hn1 hn2).mpr
    (Frame.region b F g' hgeo' _ (List.mem_append_right _ hmem))

/-- The base of the middle vertex `v1` of the geodesic of the frame `F1`, after `i` darts, with the
extension `Lx ++ (F1.g.take i)`. -/
def suffixBase {x m0 : ℕ} (b : Base ζ x m0) {X : XDPKind} {left : Bool} {m1 : ℕ}
    (F1 : Frame b X left m1) {y : ℕ} (i : ℕ) (v1 : MapVertex F1.bm.M)
    (hA1 : IsDartPathFromTo F1.bm.M (vmap F1.hR b.xv) v1 (F1.g.take i))
    (hv : vid (KState.good_stageN ζ m1) F1.bm.K v1 = y) : Base ζ y m1 where
  bm := F1.bm
  xv := v1
  hxv := hv
  s := vmap F1.hR b.s
  hs := F1.hlink.src _ b.hs
  Lx := b.Lx.map F1.ι ++ F1.g.take i
  hLx := (isDartPathFromTo_append_iff _ _ _ _).mpr ⟨vmap F1.hR b.xv, lift_dartPath F1.hR b.hLx, hA1⟩

/-- The data of a frame of the suffix base at a later cut, with geodesic `F2.g.drop i`. -/
theorem exists_suffixFrameData (hg : BeadGood ζ) {X : XDPKind} {left : Bool} {x m0 : ℕ}
    (b : Base ζ x m0) (hc0 : IsCut ζ m0) {m1 m : ℕ} (hm0 : m0 + 1 ≤ m1) (hc1 : IsCut ζ m1)
    (hm : m1 + 1 ≤ m) (hc : IsCut ζ m) (F1 : Frame b X left m1) (F2 : Frame b X left m) {y : ℕ}
    (i : ℕ) (v1 : MapVertex F1.bm.M) (hA1 : IsDartPathFromTo F1.bm.M (vmap F1.hR b.xv) v1 (F1.g.take i))
    (hv : vid (KState.good_stageN ζ m1) F1.bm.K v1 = y) (hpre : F2.eids.take i = F1.eids.take i) :
    ∃ (ι : Fin F1.bm.N ↪ Fin F2.bm.N) (hR : IsRestriction F2.bm.M F1.bm.M ι) (_ : RestrictLink hR)
      (_ : ∀ a, (F2.bm.K.e (ι a)).1 = (F1.bm.K.e a).1) (Ry : List (Fin F2.bm.N)),
      ExtPath F2.bm.M left (vmap hR v1) F2.t
        ((suffixBase b F1 i v1 hA1 hv).Lx.map ι) Ry ∧
      BarGeod F2.bm.M X left (vmap hR v1) F2.t
        ((suffixBase b F1 i v1 hA1 hv).Lx.map ι) Ry (F2.g.drop i) := by
  have hL := hg.1
  obtain ⟨ι', hR', hlink', hid'⟩ := beadRestrictLink hg hm hc1.1 hc1.2 hc.1 hc.2 F1.bm.K F2.bm.K
    F1.bm.hb F2.bm.hb
  have hcomp : ∀ a, ι' (F1.ι a) = F2.ι a := by
    intro a
    apply F2.bm.K.e.injective
    apply Subtype.ext
    rw [hid', F1.hid, F2.hid]
  have hvx : vmap hR' (vmap F1.hR b.xv) = vmap F2.hR b.xv := by
    apply vid_inj (KState.good_stageN ζ m) F2.bm.K
    rw [vid_vmap_bead hL (by omega) hc1.1 F1.bm.K F2.bm.K hR' hid',
      vid_vmap_bead hL (by omega) hc0.1 b.bm.K F1.bm.K F1.hR F1.hid,
      ← vid_vmap_bead hL (by omega) hc0.1 b.bm.K F2.bm.K F2.hR F2.hid]
  have hLx : (b.Lx.map F1.ι).map ι' = b.Lx.map F2.ι := by
    rw [List.map_map]
    congr 1
    funext a
    exact hcomp a
  have hA1' := lift_dartPath hR' hA1
  have hgeo1 := Frame.geod b F1
  have hgeo2 := Frame.geod b F2
  -- the lifted prefix is the prefix of the geodesic of `F2`
  have hg1 : (F1.g.take i).map ι' = F2.g.take i := by
    refine eq_of_map_eid_eq F2.bm.K (fun d hd => (hA1'.1.1 d hd).2)
      (fun d hd => (hgeo2.1.1.1 d (List.mem_of_mem_take hd)).2) ?_
    have e1 : (eid F2.bm.K ∘ ι') = eid F1.bm.K := by
      funext d
      simp [eid, hid']
    rw [List.map_map, e1]
    have h := hpre
    simp only [Frame.eids, ← List.map_take] at h
    exact h.symm
  have hLxy : (suffixBase b F1 i v1 hA1 hv).Lx.map ι' = b.Lx.map F2.ι ++ F2.g.take i := by
    show (b.Lx.map F1.ι ++ F1.g.take i).map ι' = _
    rw [List.map_append, hLx, hg1]
  -- the middle vertex
  have hsplit : IsDartPathFromTo F2.bm.M (vmap F2.hR b.xv) F2.t (F2.g.take i ++ F2.g.drop i) := by
    rw [List.take_append_drop]; exact hgeo2.1
  obtain ⟨v2, hA2, hB2⟩ := (isDartPathFromTo_append_iff _ _ _ _).mp hsplit
  have hA1'' : IsDartPathFromTo F2.bm.M (vmap F2.hR b.xv) (vmap hR' v1) (F2.g.take i) := by
    rw [← hvx, ← hg1]; exact hA1'
  have hv2 : vmap hR' v1 = v2 := isDartPathFromTo_endpoint hA1'' hA2
  -- the extreme directed path from the middle vertex
  have hs' : IsSourceV F2.bm.M (vmap hR' (vmap F1.hR b.s)) := hlink'.src _ (F1.hlink.src _ b.hs)
  have hLxpath : IsDartPathFromTo F2.bm.M (vmap hR' (vmap F1.hR b.s)) v2
      (b.Lx.map F2.ι ++ F2.g.take i) := by
    rw [← hLxy, ← hv2]
    exact lift_dartPath hR' (suffixBase b F1 i v1 hA1 hv).hLx
  obtain ⟨Ry, hRy⟩ := exists_extPath F2.bm.hb left hs' F2.ht hLxpath
  refine ⟨ι', hR', hlink', hid', Ry, ?_, ?_⟩
  · rw [hLxy, hv2]; exact hRy
  · rw [hLxy, hv2]
    have hb : BarGeod F2.bm.M X left (vmap F2.hR b.xv) F2.t (b.Lx.map F2.ι) F2.R
        (F2.g.take i ++ F2.g.drop i) := by
      rw [List.take_append_drop]; exact F2.hg
    exact barGeod_drop X left hb hA2 hB2 hRy

end BipolarBusemann.Internal.Section4

end
