module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedPlanar

/-!
# `BallDet` set identifications, part 1: the closed sides of a geodesic in a quadrant map (packet BD-S)

For a good quadrant map `M(ζ)` (`BeadGood ζ`) and an infinite geodesic `q` from the source `0`:

* `quad_frame0`: the bead frame of `q` (a simple source-sink dart path `g` in a bead at a cut stage).
* `quad_edge_sides_cover`: every active edge lies in one of the two closed sides `SideEdgesHalf ζ (range q) true`,
  `SideEdgesHalf ζ (range q) false` (finite form `sideDarts_union`).
* `quad_edge_sides_inter`: an active edge in both closed sides is an edge of `q` (finite form `sideDarts_inter`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

/-- **The bead frame of an infinite geodesic from the source.** -/
theorem quad_frame0 (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ} (hq : IsInfGeodesic X ζ 0 q) (t : ℕ) :
    ∃ (m N : ℕ) (M : DirectedMapWithMissing (Fin N)) (K : KIso (stageN ζ m) M) (g : List (Fin N)),
      t ≤ m ∧ IsCut ζ m ∧ IsBipolar M ∧ IsSSPath M g ∧ (∀ d ∈ g, M.tail d) ∧
      (∀ e, e < m + 1 → (e ∈ Set.range q ↔ ∃ d ∈ g, eid K d = e)) := by
  have hq' : IsInfGeodesicHP X ζ 0 q := hq
  obtain ⟨m, htm, hc⟩ := exists_cut_ge hg t
  obtain ⟨-, -, -, -, -, -, -, htailc, -⟩ := lemma_3_8_second hg.1 hc.1
  have hEm := E_length_at_cut hg.1 hc.1
  have hne : (0 : ℕ) ≠ endId ζ (m + 1) false := by
    intro h0
    have hlt : (0 : ℕ) < (stageN ζ m).E.length := by omega
    have h1 := edgeEnd_tail_eq ζ hlt
    have h2 := edgeEnd_lam_zero ζ
    have hl : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    rw [hl, h1] at h2
    exact htailc 0 hlt ((Option.some.inj h2).trans h0)
  obtain ⟨bm⟩ := exists_beadMap hg.1 hc.1
  obtain ⟨s, hs0, -⟩ := bm.hb.exists_source
  obtain ⟨tv, htv, -⟩ := bm.hb.exists_sink
  have hvid := (isSourceV_iff_vid hg.1 hc.1 bm.K s).mp hs0
  obtain ⟨g, hgeo, h1, h2⟩ := path_bridge hg.1 hc.1 hc.2 bm.hb bm.K X hvid htv hne hq'
  have hSS : IsSSPath bm.M g := isSSPath_of_dartPathFromTo bm.hb hs0 htv hgeo.1
  exact ⟨m, bm.N, bm.M, bm.K, g, htm, hc, bm.hb, hSS, fun d hd => tail_of_ssPath hSS hd,
    range_iff_of_bridge (eid bm.K) h1 h2⟩

/-- **The two closed sides cover the active edges.** -/
theorem quad_edge_sides_cover (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ} (hq : IsInfGeodesic X ζ 0 q)
    {e : ℕ} (he : IsActiveEdge ζ e) :
    e ∈ SideEdgesHalf ζ (Set.range q) true ∨ e ∈ SideEdgesHalf ζ (Set.range q) false := by
  obtain ⟨t, ht, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨m, N, M, K, g, htm, hc, hb, hSS, hgt, hP⟩ := quad_frame0 hg X hq t
  have hel : e < (stageN ζ m).E.length := lt_of_lt_of_le ht (KState.stageN_E_mono ζ htm)
  obtain ⟨d, rfl, -⟩ := exists_dart_of_edge K hel true
  have hU := sideDarts_union hb hSS
  have hd : d ∈ SideDarts M g true ∪ SideDarts M g false := by rw [hU]; trivial
  rcases hd with h | h
  · exact Or.inl ((eid_mem_sideEdges_iff hg.1 hc.1 hc.2 K hb.noMissing hgt hP true d).mpr h)
  · exact Or.inr ((eid_mem_sideEdges_iff hg.1 hc.1 hc.2 K hb.noMissing hgt hP false d).mpr h)

/-- **An active edge in both closed sides is on the geodesic.** -/
theorem quad_edge_sides_inter (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ} (hq : IsInfGeodesic X ζ 0 q)
    {e : ℕ} (he : IsActiveEdge ζ e) (h1 : e ∈ SideEdgesHalf ζ (Set.range q) true)
    (h2 : e ∈ SideEdgesHalf ζ (Set.range q) false) : e ∈ Set.range q := by
  obtain ⟨t, ht, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨m, N, M, K, g, htm, hc, hb, hSS, hgt, hP⟩ := quad_frame0 hg X hq t
  have hel : e < (stageN ζ m).E.length := lt_of_lt_of_le ht (KState.stageN_E_mono ζ htm)
  obtain ⟨d, rfl, -⟩ := exists_dart_of_edge K hel true
  have a1 := (eid_mem_sideEdges_iff hg.1 hc.1 hc.2 K hb.noMissing hgt hP true d).mp h1
  have a2 := (eid_mem_sideEdges_iff hg.1 hc.1 hc.2 K hb.noMissing hgt hP false d).mp h2
  have hI := sideDarts_inter hb hSS
  have : d ∈ SideDarts M g true ∩ SideDarts M g false := ⟨a1, a2⟩
  rw [hI] at this
  rcases this with hd | hd
  · exact (hP _ (eid_lt K hg.1 hc.1 d)).mpr ⟨d, hd, rfl⟩
  · exact (hP _ (eid_lt K hg.1 hc.1 d)).mpr ⟨_, hd, eid_edgeInv K d⟩

theorem leftFacesHalf_eq_between (ζ : ℕ → Step) (P : Set ℕ) :
    LeftFacesHalf ζ P = BetweenFacesHalf ζ P ∅ true := by
  ext f
  simp only [LeftFacesHalf, BetweenFacesHalf, Set.union_empty,
    Set.mem_empty_iff_false, not_false_eq_true, true_and, Bool.not_true, Set.mem_ofPred_eq]

/-- **(P'), mirror of (P).**  An edge off `q` with a left face of `q` on its left has a face on its right. -/
theorem quad_leftFace_not_right_boundary (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ 0 q) {e : ℕ} (he : e ∉ Set.range q) {f : ℕ}
    (hf : f ∈ LeftFacesHalf ζ (Set.range q)) (hs : faceSideHalf ζ e false = some f) :
    ∃ g, faceSideHalf ζ e true = some g := by
  obtain ⟨t, ht⟩ := bdLeak_edge_lt hs
  obtain ⟨m, N, M, K, g, htm, hc, hb, hSS, hgt, hP⟩ := quad_frame0 hg X hq t
  have hBs : ∀ e, e < m + 1 → (e ∈ (∅ : Set ℕ) ↔ ∃ d ∈ ([] : List (Fin N)), eid K d = e) := by
    intro e _; simp
  have hel : e < (stageN ζ m).E.length := lt_of_lt_of_le ht (KState.stageN_E_mono ζ htm)
  obtain ⟨d, rfl, hds⟩ := exists_dart_of_edge K hel false
  have hfd : fid K d = some f := by
    rw [← faceSide_dart K hg.1 hc.1 hc.2 d, hds]; exact hs
  rw [leftFacesHalf_eq_between] at hf
  have hreg := (mem_between_iff hg.1 hc.1 hc.2 K hP hBs hb.noMissing hgt
    (fun d hd => absurd hd List.not_mem_nil) true hfd).mp hf
  rw [regionFacesC_nil] at hreg
  simp only [↓reduceIte] at hreg
  obtain ⟨hW, hαW⟩ := notW_of_notin hg.1 hc.1 K hP hBs (by simpa using he)
  simp only [List.append_nil] at hW hαW
  have htz : M.tail d := tail_of_dartSide_false hg.1 hc.1 K hds
  have hno := bdLeak_outer_left hb hSS (z := d) hW hαW htz hreg
  obtain ⟨f', hf'⟩ := fid_some_of_not_outer K hno
  have h3 := faceSide_dart K hg.1 hc.1 hc.2 (M.edgeInv d)
  rw [eid_edgeInv, dartSide_edgeInv, hds, hf'] at h3
  exact ⟨f', h3⟩

theorem mem_sideEdgesHalf_true {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} :
    e ∈ SideEdgesHalf ζ P true ↔ e ∈ P ∨ ∃ f ∈ LeftFacesHalf ζ P,
      faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f := Iff.rfl

/-- An edge off `q` whose right face is external has a left face, which is a right face of `q`. -/
theorem quad_ext_right_leftFace (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ 0 q) {e : ℕ} (he : IsActiveEdge ζ e) (hn : e ∉ Set.range q)
    (hr : faceSideHalf ζ e true = none) :
    ∃ f, faceSideHalf ζ e false = some f ∧ f ∈ RightFacesHalf ζ (Set.range q) := by
  rcases quad_edge_sides_cover hg X hq he with h | h
  · rcases mem_sideEdgesHalf_true.1 h with h | ⟨f, hf, hs | hs⟩
    · exact absurd h hn
    · obtain ⟨g, hg'⟩ := quad_leftFace_not_right_boundary hg X hq hn hf hs
      rw [hr] at hg'; exact absurd hg' (by simp)
    · rw [hr] at hs; exact absurd hs (by simp)
  · rcases (Iff.rfl : e ∈ SideEdgesHalf ζ (Set.range q) false ↔ e ∈ Set.range q ∨
      ∃ f ∈ RightFacesHalf ζ (Set.range q), faceSideHalf ζ e false = some f ∨
        faceSideHalf ζ e true = some f).1 h with h | ⟨f, hf, hs | hs⟩
    · exact absurd h hn
    · exact ⟨f, hs, hf⟩
    · rw [hr] at hs; exact absurd hs (by simp)

/-- An edge off `q` whose left face is external has a right face, which is a left face of `q`. -/
theorem quad_ext_left_rightFace (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ 0 q) {e : ℕ} (he : IsActiveEdge ζ e) (hn : e ∉ Set.range q)
    (hl : faceSideHalf ζ e false = none) :
    ∃ f, faceSideHalf ζ e true = some f ∧ f ∈ LeftFacesHalf ζ (Set.range q) := by
  rcases quad_edge_sides_cover hg X hq he with h | h
  · rcases mem_sideEdgesHalf_true.1 h with h | ⟨f, hf, hs | hs⟩
    · exact absurd h hn
    · rw [hl] at hs; exact absurd hs (by simp)
    · exact ⟨f, hs, hf⟩
  · rcases (Iff.rfl : e ∈ SideEdgesHalf ζ (Set.range q) false ↔ e ∈ Set.range q ∨
      ∃ f ∈ RightFacesHalf ζ (Set.range q), faceSideHalf ζ e false = some f ∨
        faceSideHalf ζ e true = some f).1 h with h | ⟨f, hf, hs | hs⟩
    · exact absurd h hn
    · rw [hl] at hs; exact absurd hs (by simp)
    · obtain ⟨g, hg'⟩ := rightFace_not_left_boundary hg X hq hn hf hs
      rw [hl] at hg'; exact absurd hg' (by simp)

end BipolarBusemann.Internal.Section4

end
