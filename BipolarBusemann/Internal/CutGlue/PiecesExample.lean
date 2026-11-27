module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesMain
public import BipolarBusemann.Internal.CutGlue.SeparationExamples
public import BipolarBusemann.Internal.CutGlue.SeparationExamplesTwo

/-!
# Non-vacuity for packets CG4 and CG5: the cut pieces of the one-edge and two-edge maps

The hypotheses of `exists_cutLeft` / `exists_cutRight` are satisfiable: the one-edge map with the
path `[0]` and the two-edge directed path with `[0, 2]` are bipolar, `IsSSPath`, and their cut
pieces are bipolar with the expected boundary lengths: for the one-edge map both pieces have
`leftLen = rightLen = 1`; for the two-edge path the left piece has `leftLen = leftLen chain` and
`rightLen = |P| = 2`, the right piece `leftLen = 2` and `rightLen = rightLen chain`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

theorem oneEdge_cutLeft :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin 2),
      IsRestriction OneEdge.E M' ι ∧ Set.range ι = SideDarts OneEdge.E [0] true ∧
      (∀ d ∈ [(0 : Fin 2)], ∃ d', ι d' = OneEdge.E.edgeInv d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = 1 ∧ rightLen M' = 1 := by
  obtain ⟨N', M', ι, h1, h2, h3, h4, h5, h6⟩ :=
    exists_cutLeft OneEdge.isBipolar OneEdge.isSSPath
  exact ⟨N', M', ι, h1, h2, h3, h4, by rw [h5]; exact OneEdge.leftLen_eq, by simpa using h6⟩

theorem oneEdge_cutRight :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin 2),
      IsRestriction OneEdge.E M' ι ∧ Set.range ι = SideDarts OneEdge.E [0] false ∧
      (∀ d ∈ [(0 : Fin 2)], ∃ d', ι d' = d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = 1 ∧ rightLen M' = 1 := by
  obtain ⟨N', M', ι, h1, h2, h3, h4, h5, h6⟩ :=
    exists_cutRight OneEdge.isBipolar OneEdge.isSSPath
  exact ⟨N', M', ι, h1, h2, h3, h4, by simpa using h5, by rw [h6]; exact OneEdge.rightLen_eq⟩

theorem twoEdge_cutLeft :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin 4),
      IsRestriction TwoEdge.chain M' ι ∧ Set.range ι = SideDarts TwoEdge.chain [0, 2] true ∧
      (∀ d ∈ [(0 : Fin 4), 2], ∃ d', ι d' = TwoEdge.chain.edgeInv d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = leftLen TwoEdge.chain ∧ rightLen M' = 2 := by
  obtain ⟨N', M', ι, h1, h2, h3, h4, h5, h6⟩ :=
    exists_cutLeft TwoEdge.isBipolar TwoEdge.isSSPath
  exact ⟨N', M', ι, h1, h2, h3, h4, h5, by simpa using h6⟩

theorem twoEdge_cutRight :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin 4),
      IsRestriction TwoEdge.chain M' ι ∧ Set.range ι = SideDarts TwoEdge.chain [0, 2] false ∧
      (∀ d ∈ [(0 : Fin 4), 2], ∃ d', ι d' = d ∧ M'.IsOuter d') ∧
      IsBipolar M' ∧ leftLen M' = 2 ∧ rightLen M' = rightLen TwoEdge.chain := by
  obtain ⟨N', M', ι, h1, h2, h3, h4, h5, h6⟩ :=
    exists_cutRight TwoEdge.isBipolar TwoEdge.isSSPath
  exact ⟨N', M', ι, h1, h2, h3, h4, by simpa using h5, h6⟩

end CutGlue

end BipolarBusemann

end
