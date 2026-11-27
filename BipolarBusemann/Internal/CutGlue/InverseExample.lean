/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseCutGlue
public import BipolarBusemann.Internal.CutGlue.SeamExample
public import BipolarBusemann.Internal.CutGlue.PartsExample

/-!
# Non-vacuity of the glue geodesic and of `cut ∘ glue = id` (packet CG89)

The one-edge map is of class `ML` and of class `MR` (`isMLRep_oneEdge`, `isMRRep_oneEdge`).  The
glue of the one-edge map with itself (`glueOneEdge`) therefore satisfies, for both extremal
problems, the hypotheses of the glue geodesic theorem and of `cut ∘ glue = id`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace CutGlue

/-- CG8 for the one-edge glue: the seam is the leftmost geodesic. -/
theorem glueOneEdge_seam_leftmost (X : XDPKind) :
    IsLeftmostGeodesic (glueRep oneEdgeRep oneEdgeRep).1 X
      ((glueCfg oneEdgeRep oneEdgeRep).seamG (glueEquiv oneEdgeRep oneEdgeRep)) :=
  (glueCfg oneEdgeRep oneEdgeRep).isLeftmostGeodesic_seamG (glueEquiv oneEdgeRep oneEdgeRep)
    oneEdgeRep.2.1 oneEdgeRep.2.1 (isMLRep_oneEdge X) (isMRRep_oneEdge X)

/-- CG9 (a) for the one-edge glue: the left part is the one-edge class. -/
theorem leftPart_glueOneEdge (X : XDPKind) :
    leftPart? X (Quotient.mk (isoSetoid (1 + 1 - 1) 1 1) (glueRep oneEdgeRep oneEdgeRep)) =
      some oneEdgeClass :=
  leftPart_glueRep X oneEdgeRep oneEdgeRep (isMLRep_oneEdge X) (isMRRep_oneEdge X)

/-- CG9 (a) for the one-edge glue: the right part is the one-edge class. -/
theorem rightPart_glueOneEdge (X : XDPKind) :
    rightPart? X (Quotient.mk (isoSetoid (1 + 1 - 1) 1 1) (glueRep oneEdgeRep oneEdgeRep)) =
      some oneEdgeClass :=
  rightPart_glueRep X oneEdgeRep oneEdgeRep (isMLRep_oneEdge X) (isMRRep_oneEdge X)

/-- The geodesic length of the one-edge glue is `1`. -/
theorem geodLen_glueOneEdge (X : XDPKind) :
    geodLen? X (Quotient.mk (isoSetoid (1 + 1 - 1) 1 1) (glueRep oneEdgeRep oneEdgeRep)) =
      some 1 :=
  geodLen_glueRep X oneEdgeRep oneEdgeRep (isMLRep_oneEdge X) (isMRRep_oneEdge X)

end CutGlue

end BipolarBusemann

end
