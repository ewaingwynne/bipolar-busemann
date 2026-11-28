module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413UL
public import BipolarBusemann.Internal.Section4.Lemma413Zhat

/-!
# Lemma 4.13 (packet B3): almost sure stage-level statements proved so far

`lemma413_stage_ae` collects, almost surely on `ζ = shiftSeq ξ 0`: the finiteness and ordering of the times
(4.7), Property 4 (the step at `N^R_{k+1}` is `(1, -1)` and `λ^-_{N^R_{k+1}} = λ^+_{N^L_k - 1}`), the stage-level
content of Property 2 (`face_at_NL`), the partition of times and the infinitude of the index set of `Ẑ`.
The geometric statements (Properties 1 and 3, `β_0` membership in Property 2, the bridge to the frozen
`hatMap`, and the identification `M̂ = KMSW(Ẑ)`) are NOT proved here.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

theorem lemma413_stage_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ,
      NRk (shiftSeq ξ 0) k < NLk (shiftSeq ξ 0) k ∧
      NLk (shiftSeq ξ 0) k < NRk (shiftSeq ξ 0) (k + 1) ∧
      shiftSeq ξ 0 (NRk (shiftSeq ξ 0) (k + 1) - 1) = Step.east ∧
      endId (shiftSeq ξ 0) (NRk (shiftSeq ξ 0) (k + 1)) false =
        endId (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k - 1) true ∧
      (∃ P Z R' Lb : List ℕ,
        (stageN (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k - 1)).UL = P ++ Z ∧
        (Z.length : ℤ) = Lw1 (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k - 1) -
          Lw1 (shiftSeq ξ 0) (NRk (shiftSeq ξ 0) k) + 1 ∧
        (stageN (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k)).faces.getLast? = some (R', Lb) ∧ Z <:+ R' ∧
        Lb.head? = some (lamId (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k))) := by
  filter_upwards [ae_oscZ W] with ξ hO k
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  obtain ⟨P, Z, R', Lb, h1, -, h3, h4, h5, h6⟩ := face_at_NL hL k
  exact ⟨NRk_lt_NLk hL k, NLk_lt_NRk hL hR k, NRk_step_east hL hR k, P4_vertex hL hR k,
    P, Z, R', Lb, h1, h3, h4, h5, h6⟩

end BipolarBusemann.Internal.Section4

end
