/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalMain
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeftMain

/-!
# Prop 3.7, geometry, step 1: the q-most geodesic from a base at an arbitrary cut (packet G5b; S37.5)

The committed `exists_infGeodesicHP_prefix` chooses its own base cut `m0`.  Here the base bead is an
argument, so the prefix property can be used for the bead of any cut time (by taking the base to be that
bead):

* `exists_prefix_of_base`: for a base `b` at a cut `m0` there is an infinite geodesic `p` from `x`
  whose edges are a prefix of the geodesic edges of every frame of `b` at a later cut;
* `qmost_of_prefix`: under the barrier link such a `p` is the q-most geodesic;
* `barrierLink_of_good`: the barrier link holds for every good sample path.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The barrier link holds for every good sample path (both values of `left`). -/
theorem barrierLink_of_good (hg : BeadGood ζ) (X : XDPKind) (left : Bool) : BarrierLink ζ X left := by
  cases left
  · exact barrierLink_of_localOut hg X false (localOut_false hg X)
  · exact barrierLink_of_localOut hg X true (localOut_true hg X)

/-- The prefix lemma of `exists_infGeodesicHP_prefix` with the base given. -/
theorem exists_prefix_of_base (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {x m0 : ℕ}
    (hc0 : IsCut ζ m0) (b : Base ζ x m0) :
    ∃ p : ℕ → ℕ, IsInfGeodesicHP X ζ x p ∧
      ∀ m (_ : m0 + 1 ≤ m) (_ : IsCut ζ m) (F : Frame b X left m) (i : ℕ) (hi : i < F.eids.length),
        p i = F.eids[i] := by
  let P : ℕ → Prop := fun m => IsCut ζ m ∧ m0 + 1 ≤ m
  have hinf : (setOf P).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨m, hm, hmc⟩ := exists_cut_ge hg (max a m0 + 1)
    exact ⟨m, ⟨hmc, by omega⟩, by omega⟩
  obtain ⟨mk, hmk, hmono⟩ : ∃ mk : ℕ → ℕ, (∀ k, P (mk k)) ∧ StrictMono mk :=
    ⟨Nat.nth P, fun k => Nat.nth_mem_of_infinite hinf k, Nat.nth_strictMono hinf⟩
  let F : ∀ k, Frame b X left (mk k) := fun k =>
    Classical.choice (exists_frame hg b hc0 X left (hmk k).2 (hmk k).1)
  let E : ℕ → List ℕ := fun k => (F k).eids
  have hstep : ∀ k, ∃ k', E (k + 1) = E k ++ k' ∧ k' ≠ [] := fun k =>
    frame_prefix hg b hc0 X left (hmk k).2 (hmk k).1
      (by have := hmono (show k < k + 1 by omega); omega)
      (hmk (k + 1)).1 (F k) (F (k + 1))
  have hpre : ∀ j k, j ≤ k → E j <+: E k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih =>
      obtain ⟨k', hk', -⟩ := hstep k
      exact ih.trans ⟨k', hk'.symm⟩
  have hlen : ∀ k, k ≤ (E k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨k', hk', hne⟩ := hstep k
      rw [hk']
      have : 0 < k'.length := List.length_pos_iff.mpr hne
      simp only [List.length_append]
      omega
  have hinfgeo : IsInfGeodesicHP X ζ x (fun i => (E (i + 1)).getD i 0) := by
    apply isInfGeodesicHP_of_beadGeod hg.1 X
    intro n
    refine ⟨E (n + 1), ?_, by have := hlen (n + 1); omega, fun i hi => ?_⟩
    · refine ⟨mk (n + 1), (F (n + 1)).bm, vmap (F (n + 1)).hR b.xv, (F (n + 1)).t, (F (n + 1)).g,
        (hmk (n + 1)).1, ?_, ?_, rfl⟩
      · rw [vid_vmap_bead hg.1 (by have := (hmk (n + 1)).2; omega) hc0.1 b.bm.K (F (n + 1)).bm.K
          (F (n + 1)).hR (F (n + 1)).hid, b.hxv]
      · have := (F (n + 1)).hg
        cases left
        · exact this.1
        · exact this.1
    · have hi1 : i < (E (i + 1)).length := by have := hlen (i + 1); omega
      have h1 := getD_eq_of_prefix (hpre (i + 1) (max (i + 1) (n + 1)) (le_max_left _ _)) hi1
      have h2 := getD_eq_of_prefix (hpre (n + 1) (max (i + 1) (n + 1)) (le_max_right _ _)) hi
      exact h1.trans h2.symm
  refine ⟨_, hinfgeo, ?_⟩
  intro m hm hc F' i hi
  have hkm : m + 1 ≤ mk (m + 1) := hmono.id_le (m + 1)
  obtain ⟨kk, hkk, -⟩ := frame_prefix hg b hc0 X left hm hc hkm (hmk (m + 1)).1 F' (F (m + 1))
  have hA : F'.eids <+: E (m + 1) := ⟨kk, hkk.symm⟩
  set T := max (i + 1) (m + 1) with hT
  have hB : E (m + 1) <+: E T := hpre _ _ (le_max_right _ _)
  have hC : E (i + 1) <+: E T := hpre _ _ (le_max_left _ _)
  have hi1 : i < (E (i + 1)).length := by have := hlen (i + 1); omega
  have e1 := getD_eq_of_prefix hC hi1
  have e2 := getD_eq_of_prefix (hA.trans hB) hi
  show (E (i + 1)).getD i 0 = _
  rw [e1, ← e2]
  simp [List.getD_eq_getElem?_getD, hi]

/-- Under the barrier link, an infinite geodesic with the prefix property of a base is q-most. -/
theorem qmost_of_prefix (hg : BeadGood ζ) (X : XDPKind) (left : Bool)
    (hBL : BarrierLink ζ X left) {x m0 : ℕ} (hc0 : IsCut ζ m0) (b : Base ζ x m0) {p : ℕ → ℕ}
    (hp : IsInfGeodesicHP X ζ x p)
    (hpref : ∀ m (_ : m0 + 1 ≤ m) (_ : IsCut ζ m) (F : Frame b X left m) (i : ℕ)
      (hi : i < F.eids.length), p i = F.eids[i]) :
    IsQMostGeodesicHP left X ζ x p := by
  have hfr : ∀ n : ℕ, ∃ m, max (m0 + 1) n ≤ m ∧ IsCut ζ m := fun n => exists_cut_ge hg _
  have bridge : ∀ m (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) (p' : ℕ → ℕ),
      IsInfGeodesicHP X ζ x p' → ∃ g', IsDartGeodesic F.bm.M X (vmap F.hR b.xv) F.t g' ∧
        g'.map (eid F.bm.K) = (List.range g'.length).map p' ∧ ∀ i, p' i < m + 1 → i < g'.length :=
    fun m hm hc F p' hp' => path_bridge hg.1 hc.1 hc.2 F.bm.hb F.bm.K X
      (frame_vid hg b hc0 hm hc F) F.ht (frame_ne hg b hc0 hm hc) hp'
  have hFeid : ∀ m (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) (a : ℕ)
      (ha : a < F.g.length), eid F.bm.K F.g[a] = p a := by
    intro m hm hc F a ha
    have := hpref m hm hc F a (by simpa [Frame.eids] using ha)
    rw [this]
    simp [Frame.eids]
  have hPp : ∀ m (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m) e, e < m + 1 →
      (e ∈ Set.range p ↔ ∃ d ∈ F.g, eid F.bm.K d = e) := by
    intro m hm hc F
    obtain ⟨gp, hgeo, h1, h2⟩ := bridge m hm hc F p hp
    have hlen : gp.length = F.g.length := dnat_inj (hgeo.2.symm.trans (Frame.geod b F).2)
    have h1' : F.g.map (eid F.bm.K) = (List.range F.g.length).map p := by
      apply List.ext_getElem (by simp)
      intro i h3 h4
      simp only [List.getElem_map, List.getElem_range]
      exact hFeid m hm hc F i (by simpa using h3)
    exact range_iff_of_bridge _ h1' (hlen ▸ h2)
  have claimA : ∀ p', IsInfGeodesicHP X ζ x p' → ∀ i, p' i ∈
      BetweenEdgesHalf ζ (Set.range p) (barrierEdges ζ left x) (!left) := by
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
  exact ⟨hp, claimA⟩

/-- **Base consistency.**  The edge ids of the barrier geodesic `g0` of the base bead are a proper prefix of
the edge ids of the geodesic of every frame of the base at a later cut (`frame_prefix` with the base
bead in place of the earlier frame). -/
theorem base_prefix (hg : BeadGood ζ) {x m0 : ℕ} (b : Base ζ x m0) (hc0 : IsCut ζ m0)
    (X : XDPKind) (left : Bool) {m : ℕ} (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m)
    {t0 : MapVertex b.bm.M} (ht0 : IsSinkV b.bm.M t0) {R0 g0 : List (Fin b.bm.N)}
    (hR0 : ExtPath b.bm.M left b.xv t0 b.Lx R0) (hg0 : BarGeod b.bm.M X left b.xv t0 b.Lx R0 g0) :
    ∃ k, F.eids = g0.map (eid b.bm.K) ++ k ∧ k ≠ [] := by
  have hL := hg.1
  obtain ⟨a₀', ha₀'⟩ := exists_srcRef b.bm.hb b.hs ht0
  have ha₀ := F.hlink.corner _ _ b.hs ha₀'
  have key : ∃ k, F.g = g0.map F.ι ++ k ∧ IsDartGeodesic F.bm.M X (vmap F.hR t0) F.t k := by
    cases left
    · obtain ⟨k, hk, hkg⟩ := barrierRightmost_consistency F.hlink X b.hs ht0 F.ht b.hLx ha₀ ha₀'
        F.hRext hR0 F.hg hg0
      exact ⟨k, hk, hkg⟩
    · obtain ⟨k, hk, hkg⟩ := barrierLeftmost_consistency F.hlink X b.hs ht0 F.ht b.hLx ha₀ ha₀'
        F.hRext hR0 F.hg hg0
      exact ⟨k, hk, hkg⟩
  obtain ⟨k, hk, hkg⟩ := key
  have hne : k ≠ [] := by
    rintro rfl
    have hteq : vmap F.hR t0 = F.t := hkg.1.2.2.2 rfl
    have h1 := (isSinkV_iff_vid hL hc0.1 b.bm.K t0).mp ht0
    have h2 := (isSinkV_iff_vid hL hc.1 F.bm.K F.t).mp F.ht
    have h3 := vid_vmap_bead hL (by omega) hc0.1 b.bm.K F.bm.K F.hR F.hid t0
    have h4 := nv_le_endId_of_later hL hc0.1 hc0.2 hc.1 hm
    obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hL hc0.1
    rw [hteq, h2, h1] at h3
    omega
  refine ⟨k.map (eid F.bm.K), ?_, by simpa using hne⟩
  unfold Frame.eids
  rw [hk, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp, eid, F.hid]

theorem endId_succ_ne_zero (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) :
    endId ζ (m + 1) false ≠ 0 := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hw := (inv_stageN ζ m).wf
  have hact : (stageN ζ m).active < (stageN ζ m).E.length := hw.lt _ (by simp [hw.active_mem])
  rw [endId_succ_east_nil hUR hz]
  exact hhead0 _ hact

theorem zero_lt_nv_stage (m : ℕ) : 0 < (stageN ζ m).nv := by
  have := (inv_stageN ζ m).nv2
  omega

/-- A base for the start vertex `0` on a given bead map (with the given bead map as `bm`). -/
def baseZero (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m0 : ℕ} (hA : ζ ∈ quadA (m0 + 1))
    (bm : BeadMap ζ m0) : Base ζ 0 m0 :=
  have hx := exists_vertex_vid hL hA bm.hb bm.K (zero_lt_nv_stage m0)
  ⟨bm, Classical.choose hx, Classical.choose_spec hx, Classical.choose hx,
    (isSourceV_iff_vid hL hA bm.K _).mpr (Classical.choose_spec hx), [],
    isDartPathFromTo_nil _⟩

theorem baseZero_Lx (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m0 : ℕ} (hA : ζ ∈ quadA (m0 + 1))
    (bm : BeadMap ζ m0) : (baseZero hL hA bm).Lx = [] := rfl

theorem baseZero_bm (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m0 : ℕ} (hA : ζ ∈ quadA (m0 + 1))
    (bm : BeadMap ζ m0) : (baseZero hL hA bm).bm = bm := rfl

/-- **The q-most geodesic from `0` restricted to the bead of a cut stage `m`.**  For a good sample path,
a cut `m` and any bipolar map `M` with `K : KIso (stageN ζ m) M` (a representative of the bead), the q-most
geodesic `p` from the source is the unique one (`IsQMostGeodesicHP`), and its first `|g|` edges, where
`g` is the leftmost (`left = true`) or rightmost XDP geodesic of `M` from its source `s` to its sink `t`,
are the edges of `g`; all edges of `p` with id `< m + 1` are among them. -/
theorem bead_geodesic (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {m : ℕ} (hc : IsCut ζ m)
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M) (K : KIso (stageN ζ m) M) :
    ∃ (p : ℕ → ℕ) (s t : MapVertex M) (g : List (Fin N)),
      IsQMostGeodesicHP left X ζ 0 p ∧ IsSourceV M s ∧ IsSinkV M t ∧ IsDartGeodesic M X s t g ∧
      (∀ Q, IsDartGeodesic M X s t Q → ∀ d ∈ Q, d ∈ SideDarts M g (!left)) ∧
      g.map (eid K) = (List.range g.length).map p ∧ ∀ i, p i < m + 1 → i < g.length := by
  set b : Base ζ 0 m := baseZero hg.1 hc.1 ⟨N, M, hb, K⟩ with hbdef
  obtain ⟨t0, ht0, -⟩ := b.bm.hb.exists_sink
  obtain ⟨R0, hR0⟩ := exists_extPath b.bm.hb left b.hs ht0 b.hLx
  obtain ⟨g0, hg0⟩ := exists_barGeod b.bm.hb X left b.hs ht0 b.hLx hR0
  obtain ⟨p, hp, hpref⟩ := exists_prefix_of_base hg X left hc b
  have hBL := barrierLink_of_good hg X left
  have hq := qmost_of_prefix hg X left hBL hc b hp hpref
  have hxe : (0 : ℕ) ≠ endId ζ (m + 1) false := (endId_succ_ne_zero hg.1 hc.1).symm
  obtain ⟨gp, hgeo, h1, h2⟩ := path_bridge hg.1 hc.1 hc.2 b.bm.hb b.bm.K X
    (x := 0) (xv := b.xv) (tv := t0) b.hxv ht0 hxe hp
  have hgeo0 : IsDartGeodesic b.bm.M X b.xv t0 g0 := by
    have := hg0; cases left <;> exact this.1
  have hlen : gp.length = g0.length := dnat_inj (hgeo.2.symm.trans hgeo0.2)
  obtain ⟨m2, hm2, hc2⟩ := exists_cut_ge hg (m + 1)
  obtain ⟨F⟩ := exists_frame hg b hc X left hm2 hc2
  obtain ⟨k, hk, -⟩ := base_prefix hg b hc X left hm2 hc2 F ht0 hR0 hg0
  have hpg : ∀ i (hi : i < g0.length), p i = eid b.bm.K g0[i] := by
    intro i hi
    have hi' : i < F.eids.length := by rw [hk]; simp; omega
    have := hpref m2 hm2 hc2 F i hi'
    rw [this]
    simp only [hk]
    rw [List.getElem_append_left (by simpa using hi)]
    simp
  have hmap : g0.map (eid b.bm.K) = (List.range g0.length).map p := by
    apply List.ext_getElem (by simp)
    intro i h3 h4
    simp only [List.getElem_map, List.getElem_range]
    have := hpg i (by simpa using h3)
    simp [this]
  refine ⟨p, b.xv, t0, g0, hq, ?_, ht0, hgeo0, ?_, hmap, fun i hi => hlen ▸ h2 i hi⟩
  · have := (isSourceV_iff_vid hg.1 hc.1 b.bm.K b.xv).mpr b.hxv
    exact this
  · intro Q hQ d hd
    have := hg0
    have hLx : b.Lx = [] := baseZero_Lx hg.1 hc.1 _
    cases left
    · exact (this.2 Q hQ d (by rw [hLx]; exact List.mem_append_right _ hd)).1
    · exact (this.2 Q hQ d (by rw [hLx]; exact List.mem_append_right _ hd)).1

end BipolarBusemann.Internal.Quadrant

end
