module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneDictBeta
public import BipolarBusemann.Internal.Section4.BR2QAe

/-!
# The path part of the side-edge dictionary, almost surely (packet BH3)

`bh_beta_ae`: almost surely, for every `n` and `i`, the edge `λ_i` of `M_{n,∞}` is on the half-plane leftmost path
`β_n` (the frozen `betaEdgesHalf`) iff the plane edge `λ_{n+i}` is on the plane leftmost path `β_n`
(`betaVSet ξ n`).  This is item (A) of the dictionary `hlink`; the face part (B) is the identification of
`RightFacesHalf` with the plane right faces of `β_n^L ∪ β_n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust

theorem bh_beta_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (i : ℕ),
    lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W] with ξ hO hV hP h213 hG n i
  have hA := pAcyclic_of_paths ξ hP.2.2
  exact lamId_mem_betaEdgesHalf_iff hO hV hA (h213 n) (hG n) i

end BipolarBusemann.Internal.Section4

end
