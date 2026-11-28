/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideAnc
public import BipolarBusemann.Internal.CutGlue.LeftmostLocal

/-!
# Prop 3.7, geometry, step 10: the boundary dart at the source is unique (packet G5b; S37.6)

In a bipolar map there is exactly one external dart leaving the source and one entering it
(`SrcRef`); hence `bdyDartF` is unique and `bdyVtxF` is a function.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {n : ℕ} {B : DirectedMapWithMissing (Fin n)}

theorem isOuter_of_faceSucc {w : Fin n} (h : B.IsOuter (B.toCombinatorialMap.faceSucc w)) :
    B.IsOuter w := by
  change B.toCombinatorialMap.faceSucc.SameCycle B.outer _
  change B.toCombinatorialMap.faceSucc.SameCycle B.outer (B.toCombinatorialMap.faceSucc w) at h
  exact (Equiv.Perm.sameCycle_apply_right).mp h

theorem bdyDartF_unique (hB : IsBipolar B) (side : Bool) {y1 y2 : Fin n} (h1 : bdyDartF side B y1)
    (h2 : bdyDartF side B y2) : y1 = y2 := by
  obtain ⟨s, hs, hsu⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  cases side
  · -- right: the reverse dart enters the source
    obtain ⟨o1, -, -, hs1⟩ := h1
    obtain ⟨o2, -, -, hs2⟩ := h2
    have e1 : B.edgeInv y1 = a₀ := by
      apply ha₀.2.1
      · change dartTailVertex B (B.edgeInv y1) = s
        have : dartTailVertex B (B.edgeInv y1) = dartHeadVertex B y1 := rfl
        rw [this]; exact (hsu _ hs1).symm ▸ rfl
      · rw [B.edgeInv_invol]; exact o1
    have e2 : B.edgeInv y2 = a₀ := by
      apply ha₀.2.1
      · change dartTailVertex B (B.edgeInv y2) = s
        have : dartTailVertex B (B.edgeInv y2) = dartHeadVertex B y2 := rfl
        rw [this]; exact (hsu _ hs2).symm ▸ rfl
      · rw [B.edgeInv_invol]; exact o2
    have := e1.trans e2.symm
    simpa using congrArg B.edgeInv this
  · -- left: `rot y` is the unique dart with outer reverse at the source
    have key : ∀ y : Fin n, bdyDartF true B y → B.rot y = a₀ := by
      rintro y ⟨oy, -, -, hsy⟩
      apply ha₀.2.1
      · rw [vtx_rot']; exact hsu _ hsy
      · have hφ : B.toCombinatorialMap.faceSucc (B.edgeInv (B.rot y)) = y := by
          change B.rot.symm (B.edgeInv (B.edgeInv (B.rot y))) = y
          rw [B.edgeInv_invol]; simp
        apply isOuter_of_faceSucc
        rw [hφ]; exact oy
    exact B.rot.injective ((key y1 h1).trans (key y2 h2).symm)

end BipolarBusemann.Internal.Quadrant

end
