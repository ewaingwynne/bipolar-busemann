module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodFrameLoc

/-!
# Existence and uniqueness of the `q`-most geodesic, from the barrier link (packet G4c, part 5)

`BarrierLink ζ X left` is the statement of the barrier link: for every frame of every base at a later
cut time, the old edges (`< m + 1`) of the frozen barrier `barrierEdges ζ left x` are the edges of the
extreme directed path `F.R` of the frame.  Its proof is a separate packet; the theorem
`exists_unique_qmost_of_barrierLink` is the rest of Lemma 3.6 for the corrected definition (steps 5-7
of the design), conditional on it.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- **The barrier link** (the statement still to be proved from the selector dynamics): the old edges of
the frozen rightmost (resp. leftmost) path from `x` are those of the extreme directed path `F.R` of
every frame. -/
def BarrierLink (ζ : ℕ → Step) (X : XDPKind) (left : Bool) : Prop :=
  ∀ (x m0 : ℕ) (b : Base ζ x m0), IsCut ζ m0 → ∀ m, m0 + 1 ≤ m → IsCut ζ m →
    ∀ F : Frame b X left m, ∀ e, e < m + 1 →
      (e ∈ barrierEdges ζ left x ↔ ∃ d ∈ F.R, eid F.bm.K d = e)

theorem map_eq_getElem {α : Type*} (f : α → ℕ) {p : ℕ → ℕ} {g : List α}
    (h : g.map f = (List.range g.length).map p) (a : ℕ) (ha : a < g.length) : f g[a] = p a := by
  have := congrArg (fun l => l[a]?) h
  simpa [ha] using this

theorem mem_sideDarts_of_mem {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M)
    {P : List (Fin N)} (hP : IsSSPath M P) (c : Bool) {d : Fin N} (hd : d ∈ P) :
    d ∈ SideDarts M P c := by
  have : d ∈ SideDarts M P true ∩ SideDarts M P false := by
    rw [sideDarts_inter hb hP]; exact Or.inl hd
  cases c
  · exact this.2
  · exact this.1

section Frame

variable (hg : BeadGood ζ) {x m0 : ℕ} (b : Base ζ x m0) (hc0 : IsCut ζ m0)
  {X : XDPKind} {left : Bool} {m : ℕ} (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m)

include hg hc

/-- `sides_localise` for the dart lists of a frame. -/
theorem frame_between {g : List (Fin F.bm.N)}
    (hgp : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t g) {P Bs : Set ℕ}
    (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid F.bm.K d = e))
    (hBs : ∀ e, e < m + 1 → (e ∈ Bs ↔ ∃ d ∈ F.R, eid F.bm.K d = e))
    {d : Fin F.bm.N} (hdLx : d ∉ b.Lx.map F.ι) (hαLx : F.bm.M.edgeInv d ∉ b.Lx.map F.ι) :
    eid F.bm.K d ∈ BetweenEdgesHalf ζ P Bs (!left) ↔
      d ∈ BarrierRegion F.bm.M (b.Lx.map F.ι ++ g) (b.Lx.map F.ι ++ F.R) (!left) := by
  have hRp : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t F.R := by
    have := F.hRext
    cases left
    · exact this.1
    · exact this.1
  have hgs : ∀ d ∈ g, d ∈ SideDarts F.bm.M (b.Lx.map F.ι ++ F.R) (!(!left)) := by
    intro d hd
    have := F.hRext
    cases left
    · exact this.2 g hgp d (List.mem_append_right _ hd)
    · exact this.2 g hgp d (List.mem_append_right _ hd)
  exact sides_localise hg.1 hc.1 hc.2 F.bm.hb F.bm.K (frame_ss b F hgp) (frame_ss b F hRp) (!left)
    hgs hP hBs hdLx hαLx

end Frame

/-- **Lemma 3.6 for the corrected definition, from the barrier link.** -/
theorem exists_unique_qmost_of_barrierLink (hg : BeadGood ζ) (X : XDPKind) (left : Bool)
    (hBL : BarrierLink ζ X left) (x : ℕ) : ∃! p, IsQMostGeodesicHP left X ζ x p := by
  obtain ⟨m0, hc0, b, p, hp, hpref⟩ := exists_infGeodesicHP_prefix hg X left x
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
  refine ⟨p, ⟨hp, claimA⟩, fun p1 hp1 => ?_⟩
  funext i
  obtain ⟨m, hmge, hc⟩ := hfr (max (p i) (p1 i))
  have hm : m0 + 1 ≤ m := le_trans (le_max_left _ _) hmge
  have hm2 := le_trans (le_max_right _ _) hmge
  have hpi : p i < m + 1 := by have := le_max_left (p i) (p1 i); omega
  have hp1i : p1 i < m + 1 := by have := le_max_right (p i) (p1 i); omega
  obtain ⟨F⟩ := exists_frame hg b hc0 X left hm hc
  obtain ⟨g1, hgeo1, h1, h2⟩ := bridge m hm hc F p1 hp1.1
  have hP1 := range_iff_of_bridge _ h1 h2
  have hA : ∀ d ∈ b.Lx.map F.ι ++ F.g,
      d ∈ SideDarts F.bm.M (b.Lx.map F.ι ++ g1) (!left) := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact mem_sideDarts_of_mem F.bm.hb (frame_ss b F hgeo1.1) _ (List.mem_append_left _ h)
    · obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp h
      obtain ⟨hn1, hn2⟩ := frame_notin b F (Frame.geod b F).1 h
      have hmem := hp1.2 p hp a
      rw [← hFeid m hm hc F a ha] at hmem
      exact ((frame_between hg b hc F hgeo1.1 hP1 (hBL x m0 b hc0 m hm hc F) hn1 hn2).mp hmem).1
  have hB' : ∀ d ∈ b.Lx.map F.ι ++ g1,
      d ∈ SideDarts F.bm.M (b.Lx.map F.ι ++ F.g) (!left) := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact mem_sideDarts_of_mem F.bm.hb (frame_ss b F (Frame.geod b F).1) _
        (List.mem_append_left _ h)
    · obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp h
      obtain ⟨hn1, hn2⟩ := frame_notin b F hgeo1.1 h
      have hmem := claimA p1 hp1.1 a
      rw [← map_eq_getElem _ h1 a ha] at hmem
      exact ((frame_between hg b hc F (Frame.geod b F).1 (hPp m hm hc F)
        (hBL x m0 b hc0 m hm hc F) hn1 hn2).mp hmem).1
  have heq := ssPath_eq_of_sides F.bm.hb (frame_ss b F (Frame.geod b F).1)
    (frame_ss b F hgeo1.1) (!left) hA hB'
  have hg1 : F.g = g1 := List.append_cancel_left heq
  subst hg1
  have hi := h2 i hp1i
  rw [← map_eq_getElem _ h1 i hi]
  exact hFeid m hm hc F i hi

end BipolarBusemann.Internal.Quadrant

end
