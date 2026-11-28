module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdLeakQuad
public import BipolarBusemann.Internal.Quadrant.Prop37SideAnc
public import BipolarBusemann.Internal.Section4.PlaneRotHat

/-!
# Lemma 4.5, the planar fact (P) of the side identification (packet B9A-REST, (S))

`rightFace_not_left_boundary`: in a good quadrant map `M(ζ)` (`BeadGood ζ`), let `q` be an infinite geodesic
from the source `0`.  An edge off `q` with a right face of `q` on its right has a (non-external) face on its
left: a right face of `q` does not touch the left boundary of the quadrant from the right.

Proof: at a cut stage `m` containing the edge, the old edges of `q` form a simple source-sink dart path `g`
of the bead (`path_bridge` from the source, so no extension is needed); the right faces of `q` on the bead
are the right faces of `g` (`mem_between_iff` with an empty barrier, `regionFacesC_nil`), and a forward dart off
`g` whose right face is a right face of `g` does not have the external face on its left (`bdLeak_outer_right`,
the side colouring).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

theorem rightFacesHalf_eq_between (ζ : ℕ → Step) (P : Set ℕ) :
    RightFacesHalf ζ P = BetweenFacesHalf ζ P ∅ false := by
  ext f
  simp only [RightFacesHalf, BetweenFacesHalf, Set.union_empty,
    Set.mem_empty_iff_false, not_false_eq_true, true_and, Bool.not_false, Set.mem_ofPred_eq]

/-- **(P).**  An edge off `q` with a right face of `q` on its right has a face on its left. -/
theorem rightFace_not_left_boundary (hg : BeadGood ζ) (X : XDPKind) {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ 0 q) {e : ℕ} (he : e ∉ Set.range q) {f : ℕ}
    (hf : f ∈ RightFacesHalf ζ (Set.range q)) (hs : faceSideHalf ζ e true = some f) :
    ∃ g, faceSideHalf ζ e false = some g := by
  have hq' : IsInfGeodesicHP X ζ 0 q := hq
  obtain ⟨t, ht⟩ := bdLeak_edge_lt hs
  obtain ⟨m, htm, hc⟩ := exists_cut_ge hg t
  obtain ⟨-, -, -, -, -, -, -, htailc, -⟩ := lemma_3_8_second hg.1 hc.1
  have hEm := E_length_at_cut hg.1 hc.1
  -- the source `0` is not the cut vertex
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
  have hP := range_iff_of_bridge (eid bm.K) h1 h2
  have hBs : ∀ e, e < m + 1 → (e ∈ (∅ : Set ℕ) ↔ ∃ d ∈ ([] : List (Fin bm.N)), eid bm.K d = e) := by
    intro e _; simp
  have hel : e < (stageN ζ m).E.length := lt_of_lt_of_le ht (KState.stageN_E_mono ζ htm)
  obtain ⟨d, rfl, hds⟩ := exists_dart_of_edge bm.K hel true
  have hfd : fid bm.K d = some f := by
    rw [← faceSide_dart bm.K hg.1 hc.1 hc.2 d, hds]; exact hs
  have hgt : ∀ d ∈ g, bm.M.tail d := fun d hd => tail_of_ssPath hSS hd
  rw [rightFacesHalf_eq_between] at hf
  have hreg := (mem_between_iff hg.1 hc.1 hc.2 bm.K hP hBs bm.hb.noMissing hgt
    (fun d hd => absurd hd List.not_mem_nil) false hfd).mp hf
  rw [regionFacesC_nil] at hreg
  simp only [Bool.false_eq_true, ↓reduceIte] at hreg
  obtain ⟨hW, hαW⟩ := notW_of_notin hg.1 hc.1 bm.K hP hBs (by simpa using he)
  simp only [List.append_nil] at hW hαW
  have htz : bm.M.tail (bm.M.edgeInv d) :=
    tail_of_dartSide_false hg.1 hc.1 bm.K (by rw [dartSide_edgeInv, hds]; rfl)
  have hno := bdLeak_outer_right bm.hb hSS (z := bm.M.edgeInv d) hαW
    (by rw [bm.M.edgeInv_invol]; exact hW) htz (by rw [bm.M.edgeInv_invol]; exact hreg)
  obtain ⟨f', hf'⟩ := fid_some_of_not_outer bm.K hno
  have h3 := faceSide_dart bm.K hg.1 hc.1 hc.2 (bm.M.edgeInv d)
  rw [eid_edgeInv, dartSide_edgeInv, hds, hf'] at h3
  exact ⟨f', h3⟩

end BipolarBusemann.Internal.Section4

end
