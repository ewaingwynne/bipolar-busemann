/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamCongr
public import BipolarBusemann.Internal.CutGlue.ExampleOneEdge

/-!
# The glue of two maps along a seam (packet CG7, part 20): a non-vacuity example

The one-edge map `oneEdgeRep : Rep 1 1 1` is both a left piece (`ℓ = h = 1`) and a right piece
(`h = r = 1`).  Its glue with itself along the seam of length `h = 1` identifies the two edges:
the glue has `n = 1 + 1 - 1 = 1` edge (two darts), `leftLen = rightLen = 1`, and is bipolar.  (The
brief's "digon" arises as the glue of the one-edge map with a two-edge right piece; with the formula
`n = nA + nB - h` two one-edge maps glue to the one-edge map.)
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace CutGlue

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

/-- The glue of the one-edge map with itself. -/
def glueOneEdge : Rep 1 1 1 := glueRep oneEdgeRep oneEdgeRep

theorem glueOneEdge_card : Fintype.card (glueCfg oneEdgeRep oneEdgeRep).Dart = 2 := by
  have := glueCfg_card oneEdgeRep oneEdgeRep
  simpa using this

theorem glueOneEdge_bipolar :
    IsBipolar glueOneEdge.1 ∧ leftLen glueOneEdge.1 = 1 ∧ rightLen glueOneEdge.1 = 1 :=
  glueOneEdge.2

theorem glueOneEdge_numEdges : glueOneEdge.1.toCombinatorialMap.numEdges = 1 := by
  have h := glueOneEdge.1.toCombinatorialMap.two_mul_numEdges
  simp only [Fintype.card_fin] at h
  omega

/-- The glue of the one-edge map with itself is isomorphic to the one-edge map (`glue_congr`
applied to the identity isomorphisms). -/
theorem glueOneEdge_congr : Nonempty (DIso glueOneEdge.1 glueOneEdge.1) :=
  glue_congr (drefl oneEdgeRep.1) (drefl oneEdgeRep.1)

end CutGlue

end BipolarBusemann

end
