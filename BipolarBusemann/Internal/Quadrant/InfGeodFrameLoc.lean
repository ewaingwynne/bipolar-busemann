module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodPrefix
public import BipolarBusemann.Internal.Quadrant.InfGeodBridge
public import BipolarBusemann.Internal.Quadrant.InfGeodUniq
public import BipolarBusemann.Frozen.Infinite.rightPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.leftPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.BetweenEdgesHalf
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic

/-!
# Frames and the localisation of `BetweenEdgesHalf` (packet G4c, part 4)

For a frame `F` of a base at a cut time `m`, with `Lx' = b.Lx.map F.ι` and `xv' = vmap F.hR b.xv`:
`frame_between` is `sides_localise` for the dart lists of the frame, `frame_region` restates the barrier
property of `F.g`, and `range_iff_of_bridge` turns the output of `path_bridge` into the hypothesis
`hP` of `sides_localise`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

/-- The frozen barrier set: rightmost directed path edges (for the leftmost geodesic), resp. leftmost. -/
def barrierEdges (ζ : ℕ → Step) (left : Bool) (x : ℕ) : Set ℕ :=
  if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x

/-- The internal reading of the frozen `IsQMostGeodesic` (with `IsInfGeodesicHP`). -/
def IsQMostGeodesicHP (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  IsInfGeodesicHP X ζ x p ∧ ∀ p', IsInfGeodesicHP X ζ x p' → ∀ i, p' i ∈
    BetweenEdgesHalf ζ (Set.range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x)
      (!left)

theorem isQMostGeodesic_iff_HP (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) :
    BipolarBusemann.IsQMostGeodesic left X ζ x p ↔ IsQMostGeodesicHP left X ζ x p := Iff.rfl

theorem range_iff_of_bridge {α : Type*} (f : α → ℕ) {p : ℕ → ℕ} {g : List α} {m : ℕ}
    (h1 : g.map f = (List.range g.length).map p) (h2 : ∀ i, p i < m + 1 → i < g.length) :
    ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, f d = e) := by
  intro e he
  constructor
  · rintro ⟨i, rfl⟩
    have hi := h2 i he
    refine ⟨g[i], List.getElem_mem hi, ?_⟩
    have := congrArg (fun l => l[i]?) h1
    simp [List.getElem?_map, hi] at this
    exact this
  · rintro ⟨d, hd, rfl⟩
    have : f d ∈ g.map f := List.mem_map.mpr ⟨d, hd, rfl⟩
    rw [h1] at this
    obtain ⟨i, -, hi⟩ := List.mem_map.mp this
    exact ⟨i, hi⟩

section Frame

variable {ζ : ℕ → Step} (hg : BeadGood ζ) {x m0 : ℕ} (b : Base ζ x m0) (hc0 : IsCut ζ m0)
  {X : XDPKind} {left : Bool} {m : ℕ} (hm : m0 + 1 ≤ m) (hc : IsCut ζ m) (F : Frame b X left m)

include b hg hc0 hm hc

theorem frame_vid :
    vid (KState.good_stageN ζ m) F.bm.K (vmap F.hR b.xv) = x := by
  rw [vid_vmap_bead hg.1 (by omega) hc0.1 b.bm.K F.bm.K F.hR F.hid, b.hxv]

theorem frame_ne : x ≠ endId ζ (m + 1) false := by
  have h1 : x < (stageN ζ m0).nv := by rw [← b.hxv]; exact vid_lt b.bm.K b.xv
  have h2 := nv_le_endId_of_later hg.1 hc0.1 hc0.2 hc.1 hm
  omega

omit hg hc0 hm hc

theorem frame_ss {g : List (Fin F.bm.N)} (hgp : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t g) :
    IsSSPath F.bm.M (b.Lx.map F.ι ++ g) :=
  isSSPath_of_dartPathFromTo F.bm.hb (F.hlink.src _ b.hs) F.ht
    ((isDartPathFromTo_append_iff _ _ _ _).mpr ⟨_, lift_dartPath F.hR b.hLx, hgp⟩)

theorem frame_notin {g : List (Fin F.bm.N)} (hgp : IsDartPathFromTo F.bm.M (vmap F.hR b.xv) F.t g)
    {d : Fin F.bm.N} (hd : d ∈ g) :
    d ∉ b.Lx.map F.ι ∧ F.bm.M.edgeInv d ∉ b.Lx.map F.ι := by
  have hss := frame_ss b F hgp
  obtain ⟨s, t, -, -, -, hsimp⟩ := hss
  have hnd := IsSimplePath.nodup hsimp
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hLx := lift_dartPath F.hR b.hLx
  refine ⟨fun h => hdisj d h d hd rfl, fun h => ?_⟩
  have h1 := (hLx.1.1 _ h).2
  have h2 := (hgp.1.1 _ hd).2
  exact (FaceShape.tail_edgeInv F.bm.hb.noMissing d).mp h1 h2

theorem Frame.geod : IsDartGeodesic F.bm.M X (vmap F.hR b.xv) F.t F.g := by
  have := F.hg
  cases left
  · exact this.1
  · exact this.1

theorem Frame.region :
    ∀ g', IsDartGeodesic F.bm.M X (vmap F.hR b.xv) F.t g' →
      ∀ d ∈ b.Lx.map F.ι ++ g', d ∈ BarrierRegion F.bm.M (b.Lx.map F.ι ++ F.g)
        (b.Lx.map F.ι ++ F.R) (!left) := by
  have := F.hg
  cases left
  · exact this.2
  · exact this.2

end Frame

end BipolarBusemann.Internal.Quadrant

end
