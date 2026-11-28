module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodRegion
public import BipolarBusemann.Internal.Quadrant.InfGeodRegionLeft
public import BipolarBusemann.Internal.Quadrant.InfGeodBetween

/-!
# `sides_localise` (packet G4b, part 4)

For a cut stage `m`, a bipolar map `M` with `K : KIso (stageN ζ m) M`, a source-sink extension `Lx` of the start
vertex and darts `g`, `R` from the start vertex to the sink with `Lx ++ g`, `Lx ++ R` simple source-sink
paths, and `g` in the closed `c`-side of `Lx ++ R`: if the old edges (`< m + 1`) of the edge-id sets `P`,
`Bs` are those of `g`, `R`, then away from `Lx` an edge of the bead lies in the frozen
`BetweenEdgesHalf ζ P Bs c` iff its dart lies in G3's `BarrierRegion M (Lx ++ g) (Lx ++ R) c`.
The hypotheses on `P`, `Bs` are discharged for `P = range p` and `Bs = rightPathEdgesHalf ζ x` in the
later parts.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- **`sides_localise`.**  The frozen `BetweenEdgesHalf` of the infinite map, restricted to the edges of a
bead, is the finite barrier region of G3 (away from the extension `Lx`).  The side condition `hgs` says that
`g` lies in the closed `c`-side of the barrier path (for the leftmost geodesic, `c = false`, this is the
defining property of the rightmost directed path). -/
theorem sides_localise (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    (hb : IsBipolar M) (K : KIso (stageN ζ m) M) {Lx g R : List (Fin N)} {P Bs : Set ℕ}
    (hAp : IsSSPath M (Lx ++ g)) (hBp : IsSSPath M (Lx ++ R)) (c : Bool)
    (hgs : ∀ d ∈ g, d ∈ SideDarts M (Lx ++ R) (!c))
    (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid K d = e))
    (hBs : ∀ e, e < m + 1 → (e ∈ Bs ↔ ∃ d ∈ R, eid K d = e))
    {d : Fin N} (hdLx : d ∉ Lx) (hαLx : M.edgeInv d ∉ Lx) :
    eid K d ∈ BetweenEdgesHalf ζ P Bs c ↔ d ∈ BarrierRegion M (Lx ++ g) (Lx ++ R) c := by
  have hgt : ∀ x ∈ g, M.tail x := fun x hx => tail_of_ssPath hAp (List.mem_append_right _ hx)
  have hRt : ∀ x ∈ R, M.tail x := fun x hx => tail_of_ssPath hBp (List.mem_append_right _ hx)
  rw [between_iff hL hA hB K hP hBs hb.noMissing hgt hRt c d]
  cases c
  · rw [region_iff hb hAp hBp (by simpa using hgs) hdLx hαLx]
    rfl
  · rw [region_iff_left hb hAp hBp (by simpa using hgs) hdLx hαLx]

end BipolarBusemann.Internal.Quadrant

end
