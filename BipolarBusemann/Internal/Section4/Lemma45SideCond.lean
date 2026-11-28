module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod

/-!
# Lemma 4.5, the right side at `τ_k` is the quadrant side (packet B9a)

* `ae_qSide_right_eq_hat_of_sides_ball`: **conditional helper** (not the statement `ae_qSide_right_eq_hat`).
  The two facts left to prove are
  (S) the edge set to the right of `P = ι ∘ P̂` in `M_{0,∞}` is the image of the edge set to the right of `P̂`
      in `M(Ẑ)`, and
  (B) the ball limit of `M_{0,∞}` restricted to `ι '' D̂` and rooted at `ι (P̂ 0)` is the ball limit of the
      quadrant map restricted to `D̂` (BR2 for closed edge subsets).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Infrastructure.Walk

theorem ae_qSide_right_eq_hat_of_sides_ball (W : Weights) (X : XDPKind) (left : Bool)
    (hS : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
    (hB : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        ballOfSub (shiftSeq ξ 0) (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
          ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (Zhat (shiftSeq ξ (n : ℤ))) (SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
          ∅ (q 0)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k n : ℕ), tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left X false (shiftSeq ξ 0) (k : ℤ) =
        qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0 := by
  filter_upwards [ae_qGeod_hat W X left, hS, hB] with ξ hg hS' hB' k n hn
  obtain ⟨q, hq0, hqq, hqk⟩ := hg (k : ℤ) n hn
  unfold qSideMap
  rw [hqk, hq0]
  simp only [Option.bind_some]
  have hr : Set.range (fun i => hatEdgeId ξ n (q i)) = hatEdgeId ξ n '' Set.range q := by
    ext x; simp [Set.mem_range, Set.mem_image, eq_comm]
  rw [hr, hS' (k : ℤ) n hn q hqq]
  exact hB' (k : ℤ) n hn q hqq

end BipolarBusemann.Internal.Section4

end
