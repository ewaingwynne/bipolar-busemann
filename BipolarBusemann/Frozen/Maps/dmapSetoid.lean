/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.DIso

/-!
# `dmapSetoid`: The isomorphism relation of finite directed maps with missing edges, on all maps ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The isomorphism relation of finite directed maps with missing edges, on all maps
`DirectedMapWithMissing (Fin N)` (`N` arbitrary), as a setoid; `iseqv` is proved (identity,
inverse, composition of `DIso`).  Source: `paper.txt:L82, L102-110, L547-556`. -/
def dmapSetoid : Setoid (Σ N : ℕ, DirectedMapWithMissing (Fin N)) where
  r M M' := Nonempty (DIso M.2 M'.2)
  iseqv :=
    { refl := fun M => ⟨{ e := Equiv.refl _, edgeInv := fun d => rfl, rot := fun d => rfl, missing := fun d => Iff.rfl, tail := fun d => Iff.rfl, outer := fun d => Iff.rfl }⟩,
      symm := fun {M M'} ⟨h⟩ => ⟨{
        e := h.e.symm,
        edgeInv := fun d => by rw [Equiv.symm_apply_eq, h.edgeInv, Equiv.apply_symm_apply],
        rot := fun d => by rw [Equiv.symm_apply_eq, h.rot, Equiv.apply_symm_apply],
        missing := fun d => by simpa using (h.missing (h.e.symm d)).symm,
        tail := fun d => by simpa using (h.tail (h.e.symm d)).symm,
        outer := fun d => by simpa using (h.outer (h.e.symm d)).symm }⟩,
      trans := fun {M M' M''} ⟨h⟩ ⟨h'⟩ => ⟨{
        e := h.e.trans h'.e,
        edgeInv := fun d => by simp [h.edgeInv, h'.edgeInv],
        rot := fun d => by simp [h.rot, h'.rot],
        missing := fun d => (h.missing d).trans (h'.missing (h.e d)),
        tail := fun d => (h.tail d).trans (h'.tail (h.e d)),
        outer := fun d => (h.outer d).trans (h'.outer (h.e d)) }⟩ }

end BipolarBusemann

end

end
