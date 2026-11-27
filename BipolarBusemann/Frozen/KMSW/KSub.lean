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
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Local.RFMap
public import BipolarBusemann.Frozen.KMSW.KState_rotIter_opt

/-!
# `KSub`: The finite rooted flagged map `A` is the restriction of the map of the state `s` to the ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The finite rooted flagged map `A` is the restriction of the map of the state `s` to the edges with ids in
`D`, with the edges with ids in `Xm` additionally flagged as missing, rooted at the dart `r0`: a bijection of the
darts of `A` with the darts of `s` of edges in `D`, commuting with the edge involution (`d ↦ d xor 1`), whose
rotation is the first return of the rotation of `s` to this dart set, with the flags of `s` (and `Xm`), `tail`
the forward dart of a non-missing edge, and root `r0`.  This is a RELATION to the abstract carrier (no
proof obligation inside a definition; same pattern as `KIso`).  Source: `paper.txt:L847-876`. -/
structure KSub {N : ℕ} (s : KState) (D Xm : Set ℕ) (r0 : ℕ) (A : RFMap N) where
  e : Fin N ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D}
  edgeInv : ∀ x, (e (A.edgeInv x)).1 = (e x).1 ^^^ 1
  rot : ∀ x, ∃ m, 0 < m ∧ s.rotIter? m (e x).1 = some (e (A.rot x)).1 ∧
    ∀ j, 0 < j → j < m → ∀ y, s.rotIter? j (e x).1 = some y → ¬ (y < 2 * s.E.length ∧ y / 2 ∈ D)
  missing : ∀ x, A.missing x = true ↔
    ((e x).1 / 2 ∈ Xm ∨ (s.E[(e x).1 / 2]?.map ERec.missing) = some true)
  tail : ∀ x, A.tail x = true ↔ ((e x).1 % 2 = 0 ∧ A.missing x = false)
  root : (e A.root).1 = r0

end BipolarBusemann

end

end
