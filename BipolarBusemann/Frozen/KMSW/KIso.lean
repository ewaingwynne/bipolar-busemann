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
public import BipolarBusemann.Frozen.KMSW.KState_outerCycle
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt
public import BipolarBusemann.Frozen.KMSW.KState_Dart
public import BipolarBusemann.Frozen.KMSW.KState_presentFwd

/-!
# `KIso`: The state `s` represents the abstract map `M`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The state `s` represents the abstract map `M`: a bijection of the darts of `M` with the darts of
`s` commuting with the edge involution (`d ↦ d xor 1`), with the face permutation (`phi?` is
`faceSucc`: both are "next dart on the face on the left"), preserving missing edges and the forward
(tail) darts, and sending the marked dart of `M` into the external `phi`-cycle.  This is the RELATIONAL
link between the list-based procedure and the abstract carrier (no proof obligation inside a
definition).  Source: `paper.txt:L702-708`. -/
structure KIso {N : ℕ} (s : KState) (M : DirectedMapWithMissing (Fin N)) where
  e : Fin N ≃ s.Dart
  edgeInv : ∀ d, (e (M.edgeInv d)).1 = (e d).1 ^^^ 1
  phi : ∀ d, s.phi? (e d).1 = some (e (M.toCombinatorialMap.faceSucc d)).1
  missing : ∀ d, M.missing d ↔ ((s.E[(e d).1 / 2]?).map ERec.missing = some true)
  tail : ∀ d, M.tail d ↔ s.presentFwd (e d).1 = true
  outer : (e M.outer).1 ∈ s.outerCycle

end BipolarBusemann

end

end
