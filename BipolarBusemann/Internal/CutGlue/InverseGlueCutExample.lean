/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseGlueCut
public import BipolarBusemann.Internal.CutGlue.ExampleTwoEdge
public import BipolarBusemann.Internal.CutGlue.PiecesExample

/-!
# Non-vacuity of `glue_cut_diso` (packet CG9b)

The hypotheses of `glue_cut_diso` are satisfiable on the two-edge directed path `TwoEdge.chain`
(four darts): it is bipolar, `[0, 2]` is its leftmost geodesic for both extremal problems, the two cut
pieces exist (`exists_cutLeft`, `exists_cutRight`), and a seam configuration for them exists
(`exists_cfg`).  The glue of the two cut pieces is then isomorphic to the chain.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

/-- `glue_cut_diso` on the two-edge map: the glue of the cut pieces along `[0, 2]` is the chain. -/
theorem glue_cut_diso_twoEdge (X : XDPKind) :
    ∃ (N' N'' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (M'' : DirectedMapWithMissing (Fin N''))
      (C : SeamCfg M' M'') (N₀ : ℕ) (e : C.Dart ≃ Fin N₀),
      Nonempty (DIso (relabelG e C.glueMap) TwoEdge.chain) := by
  obtain ⟨N', M', ι₁, hR₁, hr₁, hm₁, hb₁, hl₁, hrr₁⟩ :=
    exists_cutLeft TwoEdge.isBipolar TwoEdge.isSSPath
  obtain ⟨N'', M'', ι₂, hR₂, hr₂, hm₂, hb₂, hl₂, hrr₂⟩ :=
    exists_cutRight TwoEdge.isBipolar TwoEdge.isSSPath
  obtain ⟨C, -⟩ := exists_cfg hb₁ hb₂ (by rw [hrr₁, hl₂])
  refine ⟨N', N'', M', M'', C, _, Fintype.equivFin C.Dart, ?_⟩
  exact glue_cut_diso TwoEdge.isBipolar (TwoEdge.isLeftmostGeodesic_chain X) hR₁ hr₁ hm₁ hR₂ hr₂
    hm₂ C _

end CutGlue

end BipolarBusemann

end
