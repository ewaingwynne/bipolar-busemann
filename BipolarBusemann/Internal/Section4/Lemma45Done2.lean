module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1CFinal

/-!
# Lemma 4.5, unconditional (packet H1B-F)

`lemma45`: the interface statement of `review/plans/chain47-interface.md` §5: for every `k`, almost surely both sides
of the `q`-most geodesic from `x_k` are defined; the two sides are independent; the right sides for `k ≥ 0` and the
left sides for `k ≤ 0` have the same law as for `k = 0`.  Proof: `lemma45_of_glue_h1` (clauses 2, 3 and the
probabilistic skeleton) with the pointwise determination `h1_of_good` of clause 1 on the almost sure event `H1Good`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- **Lemma 4.5** (`paper.txt`, Lemma 4.5; interface statement of chain47 §5). -/
theorem lemma45 (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_glue_h1 W xdp left k (H1Good left xdp) (h1good_ae W xdp left) (h1_of_good left xdp)

end BipolarBusemann.Internal.Section4

end
