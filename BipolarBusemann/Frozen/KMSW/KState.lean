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

/-!
# `KState`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- A stage `(m_j, λ_j)` of the KMSW procedure (Definition 2.3, `paper.txt:L604-679`; AUTO-2 / S1-P4
for the placement and reference orientation of new missing edges): the edge records `E` (edge `e` is
the `e`-th entry), the number of vertices `nv`, and the four boundary lists of Definition 2.2
(`paper.txt:L573-586`) as lists of edge ids in the direction of the orientation: `UL` upper-left (its
last entry is the active edge), `UR` upper-right (missing), `LR` lower-right, `LL` lower-left
(missing); and, for each face created so far, its right boundary `(forward edges)` and left boundary
(edges traversed backwards).  The map is the rotation system whose face permutation is `phi?`. -/
structure KState where
  E : List ERec
  nv : ℕ
  UL : List ℕ
  UR : List ℕ
  LR : List ℕ
  LL : List ℕ
  faces : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr

end BipolarBusemann

end

end
