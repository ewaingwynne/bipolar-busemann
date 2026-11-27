/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_faceCycle
public import BipolarBusemann.Frozen.KMSW.KState_phi_opt

/-!
# `faceIdOfDart`: The id of the recorded face of the state that has the dart `d` on its boundary cycle
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The id of the recorded face of the state that has the dart `d` on its boundary cycle (the face on the left
of `d`), identified with the id of the new active edge `λ_j` created with it (the first edge of its
left boundary); `none` if `d` is on the external face or on no recorded face.  Source: `paper.txt:L661-678`. -/
def faceIdOfDart (s : KState) (d : ℕ) : Option ℕ :=
  (s.faces.find? fun rl => d ∈ KState.faceCycle rl).bind fun rl => rl.2.head?

end BipolarBusemann

end

end
