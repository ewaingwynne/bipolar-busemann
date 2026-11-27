module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound
public import BipolarBusemann.Internal.CutGlue.PiecesVertices

/-!
# The Euler characteristic of the cut pieces (packet CG5, part 4)

Let `M₁`, `M₂` be the restrictions of the bipolar map `M` to the closed left and right sides of the
source-sink path `P`.  Counting vertices, edges and faces (parts 2 and 3) gives

`χ(M₁) + χ(M₂) = χ(M) + c₁ + c₂ = 2 + c₁ + c₂`,

where `c_i ≥ 1` is the number of `φ'`-cycles of `M_i` containing no inner dart of the colour of the
side (the new external face).  If both pieces are connected, `χ(M_i) ≤ 2`
(`eulerChar_le_two_of_isConnected`), hence `c₁ = c₂ = 1` and `χ(M_i) = 2`.  In particular each piece
has exactly one new external face.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem exists_seam (c : Bool) : ∃ q ∈ SideDarts M P c, side q ≠ c := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  cases c
  · refine ⟨p, ?_, ?_⟩
    · rw [h.mem_sideDarts_iff]; exact Or.inr (h.side_edgeInv_of_mem hp)
    · rw [h.side_of_mem hp]; decide
  · refine ⟨M.edgeInv p, ?_, ?_⟩
    · rw [h.mem_sideDarts_iff, M.edgeInv_invol]; exact Or.inr (h.side_of_mem hp)
    · rw [h.side_edgeInv_of_mem hp]; decide

/-- The number of `φ'`-cycles of the restriction containing no inner dart of colour `c`. -/
def cOut (M : DirectedMapWithMissing (Fin N)) (side : Fin N → Bool) (c : Bool)
    {N' : ℕ} (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N) : ℕ :=
  (cycMeet M'.toCombinatorialMap.faceSucc (Dp M side c ι))ᶜ.ncard

theorem cOut_pos {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
    (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c) :
    0 < cOut M side c M' ι := by
  obtain ⟨q, hq, hqs⟩ := h.exists_seam c
  rw [← hr] at hq
  obtain ⟨d, rfl⟩ := hq
  refine Set.ncard_pos (Set.toFinite _) |>.mpr ⟨Quotient.mk _ d, ?_⟩
  rintro ⟨x, hx, hxd⟩
  have hc : M'.toCombinatorialMap.faceSucc.SameCycle x d := (cyc_mk_eq_iff _ _ _).mp hxd
  have := mem_of_sameCycle_inv _ _ (h.dp_invariant hR hr) hx hc
  exact hqs this.2

theorem numFaces_restrict' {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')}
    {ι : Fin N' ↪ Fin N} (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c) :
    M'.toCombinatorialMap.numFaces =
      (cycMeet M.toCombinatorialMap.faceSucc {d | Din M side c d}).ncard + cOut M side c M' ι :=
  h.numFaces_restrict hR hr

theorem eulerChar_pair {N₁ N₂ : ℕ} {M₁ : DirectedMapWithMissing (Fin N₁)}
    {M₂ : DirectedMapWithMissing (Fin N₂)} {ι₁ : Fin N₁ ↪ Fin N} {ι₂ : Fin N₂ ↪ Fin N}
    (hR₁ : IsRestriction M M₁ ι₁) (hr₁ : Set.range ι₁ = SideDarts M P true)
    (hR₂ : IsRestriction M M₂ ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false) :
    M₁.toCombinatorialMap.eulerChar + M₂.toCombinatorialMap.eulerChar =
      2 + (cOut M side true M₁ ι₁ : ℤ) + cOut M side false M₂ ι₂ := by
  have hV := h.numVertices_eq
  rw [← hr₁, ← hr₂, ← numVertices_restrict hR₁, ← numVertices_restrict hR₂] at hV
  have hE := h.numEdges_sum (M₁ := M₁) (M₂ := M₂) hr₁ hr₂
  have hF := h.numFaces_eq
  have hF₁ := h.numFaces_restrict' hR₁ hr₁
  have hF₂ := h.numFaces_restrict' hR₂ hr₂
  have hχ : M.toCombinatorialMap.eulerChar = 2 := h.bip.planar.2
  unfold CombinatorialMap.eulerChar at hχ ⊢
  omega

theorem eulerChar_eq_two {N₁ N₂ : ℕ} {M₁ : DirectedMapWithMissing (Fin N₁)}
    {M₂ : DirectedMapWithMissing (Fin N₂)} {ι₁ : Fin N₁ ↪ Fin N} {ι₂ : Fin N₂ ↪ Fin N}
    (hR₁ : IsRestriction M M₁ ι₁) (hr₁ : Set.range ι₁ = SideDarts M P true)
    (hR₂ : IsRestriction M M₂ ι₂) (hr₂ : Set.range ι₂ = SideDarts M P false)
    (hc₁ : M₁.toCombinatorialMap.IsConnected) (hc₂ : M₂.toCombinatorialMap.IsConnected) :
    M₁.toCombinatorialMap.eulerChar = 2 ∧ M₂.toCombinatorialMap.eulerChar = 2 ∧
      cOut M side true M₁ ι₁ = 1 ∧ cOut M side false M₂ ι₂ = 1 := by
  have hpair := h.eulerChar_pair hR₁ hr₁ hR₂ hr₂
  have p₁ := h.cOut_pos hR₁ hr₁
  have p₂ := h.cOut_pos hR₂ hr₂
  obtain ⟨q, hq, -⟩ := h.exists_seam true
  obtain ⟨q', hq', -⟩ := h.exists_seam false
  rw [← hr₁] at hq
  rw [← hr₂] at hq'
  obtain ⟨d₁, -⟩ := hq
  obtain ⟨d₂, -⟩ := hq'
  have : Nonempty (Fin N₁) := ⟨d₁⟩
  have : Nonempty (Fin N₂) := ⟨d₂⟩
  have b₁ := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected M₁.toCombinatorialMap hc₁
  have b₂ := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected M₂.toCombinatorialMap hc₂
  refine ⟨by omega, by omega, by omega, by omega⟩

end CutSetup

end CutGlue

end BipolarBusemann

end
