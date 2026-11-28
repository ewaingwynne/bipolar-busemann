module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalHelpQuad

/-!
# Deterministic helpers for coalescence (packet B8a-1), part 4: the suffix property

`qmost_suffix_quad`: in a quadrant map with `BeadGood ζ`, a suffix `p (i + ·)` of the q-most geodesic `p`
from `x` is the q-most geodesic from the vertex `y` at which it starts.

Proof.  The glued geodesic of a base of `x` is q-most (`isQMostHP_of_prefix`), hence equal to `p` (uniqueness,
Lemma 3.6).  In a frame `F1` of this base at a late cut, the vertex `y` is the tail of the `i`-th dart of
the geodesic of `F1`; with the extension `Lx ++ (F1.g.take i)` it gives a base `suffixBase` of `y`.  At every
later cut the frame `Fy` of that base has geodesic the suffix `F2.g.drop i` of the geodesic of the frame
`F2` of the original base (`barGeod_drop`).  The argument that the glued geodesic of a base is q-most then
applies verbatim to the suffix, with the frames `Fy`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

/-- Mapping `drop` of an initial range. -/
theorem map_range_drop {α : Type*} (p : ℕ → α) (n i : ℕ) :
    ((List.range n).map p).drop i = (List.range (n - i)).map (fun t => p (i + t)) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]

/-- **A suffix of a q-most geodesic of a quadrant map is q-most** (planar; bead frames).  For a good
sample path `ζ`, if `p` is the q-most XDP geodesic from `x` and the `i`-th edge of `p` starts at `y`, then
`t ↦ p (i + t)` is the q-most XDP geodesic from `y`. -/
theorem qmost_suffix_quad {ζ : ℕ → Step} (hg : BeadGood ζ) (left : Bool) (X : XDPKind) {x y : ℕ}
    {p : ℕ → ℕ} (hp : IsQMostGeodesic left X ζ x p) (i : ℕ) (hy : edgeEnd ζ (p i) false = some y) :
    IsQMostGeodesic left X ζ y (fun t => p (i + t)) := by
  have hBL := barrierLink_all hg X left
  have hpHP : IsQMostGeodesicHP left X ζ x p := hp
  obtain ⟨m0, hc0, b, pb, hpb, hpref⟩ := exists_infGeodesicHP_prefix hg X left x
  have hqb := isQMostHP_of_prefix hg X left hBL hc0 b hpb hpref
  obtain ⟨p0, -, hu⟩ := exists_unique_qmost_of_barrierLink hg X left hBL x
  have hpe : p = pb := (hu p hpHP).trans (hu pb hqb).symm
  subst hpe
  -- a late cut `m1` seeing the edge `p i`
  obtain ⟨m1, hm1ge, hc1⟩ := exists_cut_ge hg (max (m0 + 1) (p i))
  have hm01 : m0 + 1 ≤ m1 := le_trans (le_max_left _ _) hm1ge
  have hpi1 : p i < m1 + 1 := by have := le_max_right (m0 + 1) (p i); omega
  obtain ⟨F1⟩ := exists_frame hg b hc0 X left hm01 hc1
  obtain ⟨-, hlt1⟩ := frame_bridge hg b hc0 hm01 hc1 F1 hpb (hpref m1 hm01 hc1 F1)
  have hiF1 : i < F1.g.length := hlt1 i hpi1
  -- the middle vertex `v1` of `F1.g` after `i` darts
  have hsplit : IsDartPathFromTo F1.bm.M (vmap F1.hR b.xv) F1.t (F1.g.take i ++ F1.g.drop i) := by
    rw [List.take_append_drop]; exact (Frame.geod b F1).1
  obtain ⟨v1, hA1, hB1⟩ := (isDartPathFromTo_append_iff _ _ _ _).mp hsplit
  have hd1 : dartTailVertex F1.bm.M F1.g[i] = v1 := by
    refine hB1.2.1 _ ?_
    simp [List.head?_drop, List.getElem?_eq_getElem hiF1]
  have hdart := (Frame.geod b F1).1.1.1 F1.g[i] (List.getElem_mem hiF1)
  have hends := dart_ends hg.1 hc1.1 F1.bm.K hdart.1 hdart.2
  have heid : eid F1.bm.K F1.g[i] = p i := by
    have := hpref m1 hm01 hc1 F1 i (by simpa [Frame.eids] using hiF1)
    simpa [Frame.eids] using this.symm
  have hv1y : vid (KState.good_stageN ζ m1) F1.bm.K v1 = y := by
    have h := hends.2.1
    rw [heid, hy, hd1] at h
    exact (Option.some.inj h).symm
  refine ⟨isInfGeodesic_shift hp.1 i hy, ?_⟩
  intro p' hp' j
  -- a later cut `m` seeing the edge `p' j`
  obtain ⟨m, hmge, hc⟩ := exists_cut_ge hg (max (m1 + 1) (p' j))
  have hm1m : m1 + 1 ≤ m := le_trans (le_max_left _ _) hmge
  have hpj : p' j < m + 1 := by have := le_max_right (m1 + 1) (p' j); omega
  have hm0m : m0 + 1 ≤ m := by omega
  obtain ⟨F2⟩ := exists_frame hg b hc0 X left hm0m hc
  obtain ⟨hmap2, hlt2⟩ := frame_bridge hg b hc0 hm0m hc F2 hpb (hpref m hm0m hc F2)
  obtain ⟨k, hk, -⟩ := frame_prefix hg b hc0 X left hm01 hc1 hm1m hc F1 F2
  have hpre : F2.eids.take i = F1.eids.take i := by
    rw [hk, List.take_append_of_le_length]
    simpa [Frame.eids] using hiF1.le
  obtain ⟨ι, hR, hlink, hid, Ry, hRext, hgFy⟩ :=
    exists_suffixFrameData hg b hc0 hm01 hc1 hm1m hc F1 F2 i v1 hA1 hv1y hpre
  let Fy : Frame (suffixBase b F1 i v1 hA1 hv1y) X left m :=
    ⟨F2.bm, ι, hR, hlink, hid, F2.t, F2.ht, Ry, F2.g.drop i, hRext, hgFy⟩
  -- the old edges of the suffix are those of `F2.g.drop i`
  have hPs : ∀ e, e < m + 1 → (e ∈ Set.range (fun t => p (i + t)) ↔
      ∃ d ∈ Fy.g, eid Fy.bm.K d = e) := by
    refine range_iff_of_bridge (eid Fy.bm.K) (g := F2.g.drop i) (p := fun t => p (i + t)) ?_ ?_
    · show (F2.g.drop i).map (eid F2.bm.K) = _
      rw [List.map_drop, hmap2, map_range_drop]
      simp
    · intro k hk'
      have := hlt2 (i + k) hk'
      simp only [List.length_drop]
      omega
  -- bridge `p'` into the bead of `Fy`
  obtain ⟨g', hgeo', h1, h2⟩ := path_bridge hg.1 hc.1 hc.2 Fy.bm.hb Fy.bm.K X
    (frame_vid hg (suffixBase b F1 i v1 hA1 hv1y) hc1 hm1m hc Fy) Fy.ht
    (frame_ne hg (suffixBase b F1 i v1 hA1 hv1y) hc1 hm1m hc) hp'
  have hj := h2 j hpj
  have hd : eid Fy.bm.K g'[j] = p' j := map_eq_getElem _ h1 j hj
  have hmem : g'[j] ∈ g' := List.getElem_mem hj
  obtain ⟨hn1, hn2⟩ := frame_notin (suffixBase b F1 i v1 hA1 hv1y) Fy hgeo'.1 hmem
  rw [← hd]
  exact (frame_between hg (suffixBase b F1 i v1 hA1 hv1y) hc Fy
    (Frame.geod (suffixBase b F1 i v1 hA1 hv1y) Fy).1 hPs
    (hBL y m1 (suffixBase b F1 i v1 hA1 hv1y) hc1 m hm1m hc Fy) hn1 hn2).mpr
    (Frame.region (suffixBase b F1 i v1 hA1 hv1y) Fy g' hgeo' _ (List.mem_append_right _ hmem))

end BipolarBusemann.Internal.Section4

end
