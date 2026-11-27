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
public import BipolarBusemann.Frozen.KMSW.KState_rotIter_opt

/-!
# `KSubDM`: The finite directed map with missing edges `M` is the restriction of the map of the state ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The finite directed map with missing edges `M` is the restriction of the map of the state `s` to the edges
with ids in `D` (as `KSub`), with `Xm` flagged as missing, and with the marked dart `M.outer` the dart `o` of
`s`: the external face of `M` is the face of the restriction containing `o`.  Source: `paper.txt:L547-556,
L847-876`. -/
structure KSubDM {N : ℕ} (s : KState) (D Xm : Set ℕ) (o : ℕ) (M : DirectedMapWithMissing (Fin N)) where
  e : Fin N ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D}
  edgeInv : ∀ x, (e (M.edgeInv x)).1 = (e x).1 ^^^ 1
  rot : ∀ x, ∃ m, 0 < m ∧ s.rotIter? m (e x).1 = some (e (M.rot x)).1 ∧
    ∀ j, 0 < j → j < m → ∀ y, s.rotIter? j (e x).1 = some y → ¬ (y < 2 * s.E.length ∧ y / 2 ∈ D)
  missing : ∀ x, M.missing x ↔
    ((e x).1 / 2 ∈ Xm ∨ (s.E[(e x).1 / 2]?.map ERec.missing) = some true)
  tail : ∀ x, M.tail x ↔ ((e x).1 % 2 = 0 ∧ ¬ M.missing x)
  outer : (e M.outer).1 = o

end BipolarBusemann

end

end
