module

public import BipolarBusemann.Internal.CutGlue.SideSets
public import BipolarBusemann.Internal.CutGlue.ExampleOneEdge

/-!
# Non-vacuity for packets CG2 and CG3: the one-edge map

On the one-edge map `OneEdge.E` the path `[0]` is a simple source-sink path (`isSSPath`), the
explicit colouring `d = 0` satisfies `IsSideColouring`, both closures `LeftFaces`, `RightFaces` are
empty (the only face is the external one), and the two sides cover everything and meet in the seam,
which is everything.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)
open DirectedDistances.PlanarMap.CombinatorialMap (singleEdge singleEdgeDirected)

namespace BipolarBusemann

namespace CutGlue

namespace OneEdge

theorem isSSPath : IsSSPath E [0] := by
  refine ⟨_, _, isSource_tail, isSink_head,
    isDartPathFromTo_single (M := E) 0 (by simp [E, singleEdgeDirected])
      (by simp [E, singleEdgeDirected]), ?_⟩
  refine ⟨(isDartPathFromTo_single (M := E) 0 (by simp [E, singleEdgeDirected])
      (by simp [E, singleEdgeDirected])).1, ?_⟩
  simpa using tail_ne_head

theorem isSideColouring : IsSideColouring E [0] (fun d => decide (d = 0)) := by
  refine ⟨?_, ?_, fun d hd => absurd (isOuter d) hd, fun d hd => ?_⟩
  · intro d hd
    rcases hd with ⟨-, ht, -⟩ | hd
    · have : d = 0 := by simpa [E, singleEdgeDirected] using ht
      simp [this]
    · simp at hd; simp [hd]
  · intro d hd
    rcases hd with ⟨-, ht, -⟩ | hd
    · have : d ≠ 0 := by rintro rfl; exact ht (by simp [E, singleEdgeDirected])
      simp [this]
    · have : d = 1 := by
        fin_cases d <;> simp_all [E, singleEdgeDirected, singleEdge]
      simp [this]
  · exfalso; apply hd
    fin_cases d
    · exact Or.inl (by simp)
    · exact Or.inr (by simp [E, singleEdgeDirected, singleEdge])

theorem leftFaces_empty : LeftFaces E [0] = ∅ := by
  rw [leftFaces_eq isBipolar isSSPath]
  ext q
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨d, ⟨-, hd⟩, -⟩
  exact hd (isOuter d)

theorem rightFaces_empty : RightFaces E [0] = ∅ := by
  rw [rightFaces_eq isBipolar isSSPath]
  ext q
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨d, ⟨-, hd⟩, -⟩
  exact hd (isOuter d)

theorem sideDarts_inter_eq : SideDarts E [0] true ∩ SideDarts E [0] false = Set.univ := by
  rw [sideDarts_eq_univ, sideDarts_eq_univ]; simp

theorem sideDarts_union_eq : SideDarts E [0] true ∪ SideDarts E [0] false = Set.univ :=
  sideDarts_union isBipolar isSSPath

end OneEdge

end CutGlue

end BipolarBusemann

end
