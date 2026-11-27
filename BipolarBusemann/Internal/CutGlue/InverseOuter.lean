/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesSide
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Outer darts at the poles are unique (packet CG9b, part 1)

In a bipolar map, the external face has exactly one dart whose tail is the source and exactly one
dart whose tail is the sink (the corners of the forward and backward runs).  These two uniqueness
statements pin down the two corner values of the face permutation of the cut-and-glued map.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- A dart whose head is the source cannot be a forward dart. -/
theorem not_tail_of_head_src (hm : ∀ d, ¬ M.missing d) {d : Fin N}
    (hs : FaceShape.IsSrc M (dartHeadVertex M d)) : ¬ M.tail d := fun ht =>
  hs ⟨dartTailVertex M d, FaceShape.step_of_tail hm ht⟩

/-- A dart whose head is the sink is a forward dart. -/
theorem tail_of_head_snk (hm : ∀ d, ¬ M.missing d) {d : Fin N}
    (hs : FaceShape.IsSnk M (dartHeadVertex M d)) : M.tail d := by
  by_contra hn
  have h1 : M.tail (M.toCombinatorialMap.edgeInv d) := (FaceShape.tail_edgeInv hm d).mpr hn
  have h2 : FaceShape.IsSnk M (dartTailVertex M (M.toCombinatorialMap.edgeInv d)) := hs
  exact FaceShape.sink_no_tail hm h2 (Equiv.Perm.SameCycle.refl _ _) h1

/-- The external face of a bipolar map has a unique dart with tail the source. -/
theorem outer_unique_src (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {d₁ d₂ : Fin N} (h₁ : M.IsOuter d₁) (h₂ : M.IsOuter d₂)
    (e₁ : dartTailVertex M d₁ = s) (e₂ : dartTailVertex M d₂ = s) : d₁ = d₂ := by
  have hm := hB.noMissing
  obtain ⟨y, a, c, hy, hsh, -, -, -, -⟩ := FaceShape.outer_shape hB hs ht
  have key : ∀ d, M.IsOuter d → dartTailVertex M d = s → d = y := by
    intro d hd hds
    set φ := M.toCombinatorialMap.faceSucc with hφ
    have hwd : φ (φ.symm d) = d := φ.apply_symm_apply d
    have hhead : dartHeadVertex M (φ.symm d) = s := by
      have := FaceShape.vtx_phi M (φ.symm d)
      rw [hwd] at this
      exact this.symm.trans hds
    have hsrc : FaceShape.IsSrc M (dartTailVertex M d) := by rw [hds]; exact hs
    have hdt : M.tail d := FaceShape.source_all_tail hm hsrc (Equiv.Perm.SameCycle.refl _ _)
    have hwt : ¬ M.tail (φ.symm d) := not_tail_of_head_src hm (by rw [hhead]; exact hs)
    have hwc : φ.SameCycle y (φ.symm d) :=
      ((FaceShape.outer_iff_sameCycle hy d).mp hd).trans ⟨-1, by simp [hφ]⟩
    have := hsh.ft_eq hwc ⟨hwt, by rw [hwd]; exact hdt⟩
    rw [hwd] at this
    exact this
  rw [key d₁ h₁ e₁, key d₂ h₂ e₂]

/-- The external face of a bipolar map has a unique dart with tail the sink. -/
theorem outer_unique_snk (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {d₁ d₂ : Fin N} (h₁ : M.IsOuter d₁) (h₂ : M.IsOuter d₂)
    (e₁ : dartTailVertex M d₁ = t) (e₂ : dartTailVertex M d₂ = t) : d₁ = d₂ := by
  have hm := hB.noMissing
  obtain ⟨y, a, c, hy, hsh, -, -, -, -⟩ := FaceShape.outer_shape hB hs ht
  have key : ∀ d, M.IsOuter d → dartTailVertex M d = t →
      M.toCombinatorialMap.faceSucc.symm d = M.toCombinatorialMap.faceSucc^[a - 1] y := by
    intro d hd hdt
    set φ := M.toCombinatorialMap.faceSucc with hφ
    have hwd : φ (φ.symm d) = d := φ.apply_symm_apply d
    have hhead : dartHeadVertex M (φ.symm d) = t := by
      have := FaceShape.vtx_phi M (φ.symm d)
      rw [hwd] at this
      exact this.symm.trans hdt
    have hsnk : FaceShape.IsSnk M (dartTailVertex M d) := by rw [hdt]; exact ht
    have hdt' : ¬ M.tail d := FaceShape.sink_no_tail hm hsnk (Equiv.Perm.SameCycle.refl _ _)
    have hwt : M.tail (φ.symm d) := tail_of_head_snk hm (by rw [hhead]; exact ht)
    have hwc : φ.SameCycle y (φ.symm d) :=
      ((FaceShape.outer_iff_sameCycle hy d).mp hd).trans ⟨-1, by simp [hφ]⟩
    exact hsh.tf_eq hwc ⟨hwt, by rw [hwd]; exact hdt'⟩
  have := (key d₁ h₁ e₁).trans (key d₂ h₂ e₂).symm
  exact (Equiv.injective _ this)

end CutGlue

end BipolarBusemann

end
