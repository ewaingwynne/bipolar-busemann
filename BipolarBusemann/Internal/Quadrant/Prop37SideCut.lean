/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideUniq
public import BipolarBusemann.Internal.CutGlue.PiecesMain
public import BipolarBusemann.Internal.CutGlue.Pieces

/-!
# Prop 3.7, geometry, step 11: the external face of a side piece (packet G5b; S37.6)

For a bipolar map `M` with a source-sink path `g` and a restriction `Ml` (`Mr`) of `M` to the closed left
(right) side of `g` with the reversed (resp. direct) darts of `g` external:
* the external darts of the piece are the left (right) boundary darts of `M`, and the reversed (direct)
  darts of `g`;
* the boundary darts of `M` lie in the piece;
* a vertex of the piece is a source iff its image in `M` is a source.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue

variable {N Nl : ℕ} {M : DirectedMapWithMissing (Fin N)} {Ml : DirectedMapWithMissing (Fin Nl)}
  {ι : Fin Nl ↪ Fin N} {g : List (Fin N)}

theorem cutLeft_facts (hB : IsBipolar M) (hP : IsSSPath M g) (hR : IsRestriction M Ml ι)
    (hr : Set.range ι = SideDarts M g true)
    (hmark : ∀ d ∈ g, ∃ d', ι d' = M.edgeInv d ∧ Ml.IsOuter d') :
    (∀ d', Ml.IsOuter d' ↔ ι d' ∈ M.ulDarts ∨ M.edgeInv (ι d') ∈ g) ∧ M.ulDarts ⊆ Set.range ι ∧
      ∀ w, IsSourceV Ml w ↔ IsSourceV M (vmap hR w) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  refine ⟨isOuter_cutLeft_iff hB hP hR hr hmark, ?_, ?_⟩
  · intro d hd
    exact CutSetup.boundary_subset_range hr ((h.mem_boundary_true d).mpr (Or.inl hd))
  · intro w
    rw [h.isSourceV_iff hR hr]
    obtain ⟨s0, -, hs0⟩ := hB.exists_source
    constructor
    · intro hw; rw [hw]; exact h.src
    · intro hw; exact (hs0 _ hw).trans (hs0 _ h.src).symm

theorem cutRight_facts (hB : IsBipolar M) (hP : IsSSPath M g) (hR : IsRestriction M Ml ι)
    (hr : Set.range ι = SideDarts M g false)
    (hmark : ∀ d ∈ g, ∃ d', ι d' = d ∧ Ml.IsOuter d') :
    (∀ d', Ml.IsOuter d' ↔ ι d' ∈ M.lrDarts ∨ ι d' ∈ g) ∧ M.lrDarts ⊆ Set.range ι ∧
      ∀ w, IsSourceV Ml w ↔ IsSourceV M (vmap hR w) := by
  obtain ⟨side, s, t, h⟩ := exists_cutSetup hB hP
  refine ⟨isOuter_cutRight_iff hB hP hR hr hmark, ?_, ?_⟩
  · intro d hd
    exact CutSetup.boundary_subset_range hr ((h.mem_boundary_false d).mpr (Or.inl hd))
  · intro w
    rw [h.isSourceV_iff hR hr]
    obtain ⟨s0, -, hs0⟩ := hB.exists_source
    constructor
    · intro hw; rw [hw]; exact h.src
    · intro hw; exact (hs0 _ hw).trans (hs0 _ h.src).symm

end BipolarBusemann.Internal.Quadrant

end
