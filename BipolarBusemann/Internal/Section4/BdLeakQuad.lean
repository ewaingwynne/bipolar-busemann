module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakFin
public import BipolarBusemann.Internal.Quadrant.InfGeodLocalLeftMain
public import BipolarBusemann.Internal.Section4.Lemma413Side

/-!
# No leak (packet BD-G2), part 2: the closure lemmas inside a quadrant map

For a good quadrant walk `ζ` (`BeadGood ζ`), a vertex `x`, an infinite geodesic `q` from `x` and the barrier
`barrierEdges ζ left x` (the rightmost directed path from `x` for `left`, the leftmost otherwise):

* `bdLeak_quad_active`: an edge id with a non-external face on one side is an active edge;
* `bdLeak_quad_seed` (**CL-seed**): an edge of `q` off the barrier has a non-external face on its seed side
  (the right side for `left`);
* `bdLeak_quad_closed` (**CL**): an edge off `q ∪ barrier` on the boundary of a face of the region
  `BetweenFacesHalf ζ (range q) barrier (!left)` has a non-external face on its other side.

All three are read off in a bead frame (`bdLeak_frame`) from the finite lemmas of part 1.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

/-- An edge id with a face on one side exists at some stage. -/
theorem bdLeak_edge_lt {e f : ℕ} {s : Bool} (h : faceSideHalf ζ e s = some f) :
    ∃ t, e < (stageN ζ t).E.length := by
  obtain ⟨t, x, y, hz, -, hmem⟩ := faceSide_origin ζ h
  have hrl := newFace_mem hz
  have hlt := (KState.good_stageN ζ (t + 1)).inv.wf.face_lt hrl
  refine ⟨t + 1, hlt e ?_⟩
  cases s
  · simp only [Bool.false_eq_true, ite_false] at hmem
    simp [hmem]
  · simp only [ite_true] at hmem
    simp [hmem]

/-- In a good quadrant map, an edge id with a non-external face on one side is an active edge. -/
theorem bdLeak_quad_active (hg : BeadGood ζ) {e f : ℕ} {s : Bool} (h : faceSideHalf ζ e s = some f) :
    IsActiveEdge ζ e := by
  obtain ⟨t, ht⟩ := bdLeak_edge_lt h
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg t
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hg.1 hc.1
  exact (hpres e (lt_of_lt_of_le ht (KState.stageN_E_mono ζ hm))).2

/-- **The bead frame of an infinite geodesic and the barrier.**  At a cut stage `m ≥ n₀` there are a bipolar
map `M` isomorphic to the stage, an extension `Lx` and dart lists `g`, `R` carrying the old edges of `q` and of
the barrier, with `g` in the closed side of `Lx ++ R`. -/
theorem bdLeak_frame (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) (n₀ : ℕ) :
    ∃ (m N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (Lx g R : List (Fin N)) (K : KIso (stageN ζ m) M),
      n₀ ≤ m ∧ IsCut ζ m ∧ IsBipolar M ∧ IsSSPath M (Lx ++ g) ∧ IsSSPath M (Lx ++ R) ∧
      (∀ d ∈ g, d ∈ SideDarts M (Lx ++ R) (!(!left))) ∧
      (∀ e, e < m + 1 → (e ∈ Set.range q ↔ ∃ d ∈ g, eid K d = e)) ∧
      (∀ e, e < m + 1 → (e ∈ barrierEdges ζ left x ↔ ∃ d ∈ R, eid K d = e)) := by
  have hq' : IsInfGeodesicHP X ζ x q := hq
  -- the start vertex exists at some stage
  obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ _).mp (hq.2.1 0).1
  have hx : x < (stageN ζ k).nv := by
    have h1 := (edgeEnd_tail_eq ζ hk).symm.trans hq.1
    rw [← Option.some.inj h1]
    exact ((KState.good_stageN ζ k).inv.wf.edge_lt hk).1
  obtain ⟨m0, hm0, hc0⟩ := exists_cut_ge hg k
  obtain ⟨b⟩ := exists_base hg.1 hc0.1 (lt_of_lt_of_le hx (BipolarBusemann.Internal.LocalLimit.Exhaust.stageN_nv_mono ζ hm0))
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (m0 + 1) n₀)
  have hm1 : m0 + 1 ≤ m := (le_max_left _ _).trans hm
  obtain ⟨F⟩ := exists_frame hg b hc0 X left hm1 hc
  obtain ⟨g', hgeo, h1, h2⟩ := path_bridge hg.1 hc.1 hc.2 F.bm.hb F.bm.K X
    (frame_vid hg b hc0 hm1 hc F) F.ht (frame_ne hg b hc0 hm1 hc) hq'
  have hRp : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t F.R := by
    have := F.hRext
    cases left
    · exact this.1
    · exact this.1
  have hgs : ∀ d ∈ g', d ∈ SideDarts F.bm.M (b.Lx.map F.ι ++ F.R) (!(!left)) := by
    intro d hd
    have := F.hRext
    cases left
    · exact this.2 g' hgeo.1 d (List.mem_append_right _ hd)
    · exact this.2 g' hgeo.1 d (List.mem_append_right _ hd)
  have hBL : BarrierLink ζ X left := by
    cases left
    · exact barrierLink_of_localOut hg X false (localOut_false hg X)
    · exact barrierLink_of_localOut hg X true (localOut_true hg X)
  exact ⟨m, F.bm.N, F.bm.M, b.Lx.map F.ι, g', F.R, F.bm.K, (le_max_right _ _).trans hm, hc,
    F.bm.hb, frame_ss b F hgeo.1, frame_ss b F hRp, hgs, range_iff_of_bridge _ h1 h2,
    hBL x m0 b hc0 m hm1 hc F⟩

/-- **CL-seed.**  An edge of the geodesic `q` off the barrier has a non-external face on its seed side. -/
theorem bdLeak_quad_seed (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) {e : ℕ} (he : e ∈ Set.range q) (heB : e ∉ barrierEdges ζ left x) :
    ∃ f, faceSideHalf ζ e left = some f := by
  obtain ⟨m, N, M, Lx, g, R, K, hem, hc, hb, hA, hBp, hgs, hP, hBs⟩ := bdLeak_frame hg X left hq e
  have hlt : e < m + 1 := by omega
  obtain ⟨d, hd, rfl⟩ := (hP e hlt).mp he
  have hdR : d ∉ R := fun h => heB ((hBs _ hlt).mpr ⟨d, h, rfl⟩)
  have hno := bdLeak_seed_not_outer hb hA hBp (!left) hgs hd hdR
  obtain ⟨f, hf⟩ := fid_some_of_not_outer K hno
  have hsd := seed_id hg.1 hc.1 hc.2 K (!left) (tail_of_ssPath hA (List.mem_append_right _ hd))
  rw [Bool.not_not] at hsd
  exact ⟨f, hsd.trans hf⟩

/-- **CL.**  An edge off `q ∪ barrier` on the boundary of a region face has a non-external face on its other
side. -/
theorem bdLeak_quad_closed (hg : BeadGood ζ) (X : XDPKind) (left : Bool) {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) {f : ℕ}
    (hf : f ∈ BetweenFacesHalf ζ (Set.range q) (barrierEdges ζ left x) (!left)) {e : ℕ} {s : Bool}
    (he : e ∉ Set.range q ∪ barrierEdges ζ left x) (hs : faceSideHalf ζ e s = some f) :
    ∃ f', faceSideHalf ζ e (!s) = some f' := by
  obtain ⟨t, ht⟩ := bdLeak_edge_lt hs
  obtain ⟨m, N, M, Lx, g, R, K, htm, hc, hb, hA, hBp, hgs, hP, hBs⟩ := bdLeak_frame hg X left hq t
  have hel : e < (stageN ζ m).E.length := lt_of_lt_of_le ht (KState.stageN_E_mono ζ htm)
  obtain ⟨d, rfl, hds⟩ := exists_dart_of_edge K hel s
  have hfd : fid K d = some f := by
    rw [← faceSide_dart K hg.1 hc.1 hc.2 d, hds]; exact hs
  have hgt : ∀ d ∈ g, M.tail d := fun d hd => tail_of_ssPath hA (List.mem_append_right _ hd)
  have hRt : ∀ d ∈ R, M.tail d := fun d hd => tail_of_ssPath hBp (List.mem_append_right _ hd)
  have hreg := (mem_between_iff hg.1 hc.1 hc.2 K hP hBs hb.noMissing hgt hRt (!left) hfd).mp hf
  obtain ⟨hW, hαW⟩ := notW_of_notin hg.1 hc.1 K hP hBs he
  have hno := bdLeak_region_not_outer hb hA hBp (!left) hgs hreg hW hαW
  obtain ⟨f', hf'⟩ := fid_some_of_not_outer K hno
  have h2 := faceSide_dart K hg.1 hc.1 hc.2 (M.edgeInv d)
  rw [eid_edgeInv, dartSide_edgeInv, hds, hf'] at h2
  exact ⟨f', h2⟩

end BipolarBusemann.Internal.Section4

end
