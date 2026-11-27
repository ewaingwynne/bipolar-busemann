module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR20
public import BipolarBusemann.Internal.KMSW.PeelR11
public import BipolarBusemann.Internal.KMSW.GlueStepFace

/-!
# The face case: `glue (peel M) ≅ M` (packet K5c, part 21)

`FaceHyp.glue_peel`: gluing the face back onto the peeled map `mkMap` of `facePlan` gives a marked map
isomorphic to `M`.  The new forward darts `newF` are the deleted run `l :: T`, the new backward darts `newB`
the reversed `α`-images (`newF_rv`, `newB_rv`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

theorem newF_rv (n : ℕ) (hn : n = P.remE.length) : (newF n).map (Plan.rv M P n hn) = P.remE := by
  apply List.ext_getElem
  · simp [newF_length, hn]
  · intro i h1 h2
    simp only [List.getElem_map]
    have h3 : i < (newF n).length := by simpa using h1
    have e1 : ((newF n)[i]'h3).1 % 2 = 0 := by rw [newF_getElem]; omega
    rw [Plan.rv_even n hn _ e1]
    simp only [newF_getElem]
    congr 1
    omega

theorem newB_rv (n : ℕ) (hn : n = P.remE.length) :
    (newB n).map (Plan.rv M P n hn) = (P.remE.map M.B.toCombinatorialMap.edgeInv).reverse := by
  apply List.ext_getElem
  · simp [newB_length, hn]
  · intro i h1 h2
    simp only [List.getElem_map]
    have h3 : i < (newB n).length := by simpa using h1
    have e1 : ((newB n)[i]'h3).1 % 2 = 1 := by rw [newB_getElem]; omega
    rw [Plan.rv_odd n hn _ e1]
    simp only [List.getElem_reverse, List.getElem_map, newB_getElem]
    congr 2
    simp only [List.length_map, ← hn]
    omega

end QMap

end BipolarBusemann

end
