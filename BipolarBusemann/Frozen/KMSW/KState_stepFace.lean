/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.KMSW.KState_active

/-!
# `KState.stepFace`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- Step `(-x, y)` of Definition 2.3 (2) (`paper.txt:L661-678`, placement S1-P4): a new face of type
`(y+1, x+1)` whose right boundary is the active edge, the `s = min(x, |UL| - 1)` edges west of it, and
`x - s` new missing edges (prepended to `LL`), and whose left boundary is the new active edge `λ_j`
followed by `y` new missing edges (prepended to `UR`).  The `x - s` and `y` new vertices get the next
vertex ids. -/
def KState.stepFace (s : KState) (x y : ℕ) : KState :=
  let k := s.UL.length
  let sU := min (k - 1) x
  let m := x - sU
  let consumed := s.UL.drop (k - 1 - sU)
  let told := (s.edge s.active).head
  let uOld := (s.edge (consumed.headD 0)).tail
  let chain : List ℕ := (List.range m).map (s.nv + ·) ++ [uOld]
  let nE := s.E.length
  let nEdges : List ℕ := (List.range m).map (nE + ·)
  let nRecs : List ERec := (List.range m).map fun i => ⟨chain.getD i 0, chain.getD (i + 1) 0, true⟩
  let sf := chain.headD 0
  let nv1 := s.nv + m
  let ls : List ℕ := [sf] ++ (List.range y).map (nv1 + ·) ++ [told]
  let lam := nE + m
  let lamRec : ERec := ⟨ls.getD 0 0, ls.getD 1 0, false⟩
  let mEdges : List ℕ := (List.range y).map (lam + 1 + ·)
  let mRecs : List ERec := (List.range y).map fun i => ⟨ls.getD (i + 1) 0, ls.getD (i + 2) 0, true⟩
  { E := s.E ++ nRecs ++ [lamRec] ++ mRecs
    nv := nv1 + y
    UL := s.UL.take (k - 1 - sU) ++ [lam]
    UR := mEdges ++ s.UR
    LR := s.LR
    LL := nEdges ++ s.LL
    faces := s.faces ++ [(nEdges ++ consumed, lam :: mEdges)] }

end BipolarBusemann

end

end
