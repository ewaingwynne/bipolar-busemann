module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Chain
public import BipolarBusemann.Internal.Section4.BallDetH2Stub
public import BipolarBusemann.Internal.Section4.CompareFace

/-!
# `h2`: root data of the piece `C` (packet H2-rest, gap 2)

`h2r_root`: at a context `CmpCtx ξ n`, the first edge of `β_n` (the value of `leftOutHalf` at the root of
`M_{n,∞}`) is `λ_{jdict i0}` for an edge `λ̂_{i0}` of `M(ẑ)` (`beta_edge_hat`).  In `M_{0,∞}` its image
`e₀ = hatEdgeId ξ n (lamId ẑ i0)` is the edge `λ_{n + jdict i0}`; it is an edge of `PrimeEdges ξ n` (the face on
its left in the plane is a face of `M̂'`), and its tail is the root vertex `x = endId ζ₀ n false` of the west
time.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

theorem h2r_root (hc : CmpCtx ξ n) :
    ∃ i0 : ℕ,
      leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
        some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0)) ∧
      hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) =
        lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i0) ∧
      hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n ∧
      edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) false =
        some (endId (shiftSeq ξ 0) n false) := by
  have h1 : leftPathHalf (shiftSeq ξ (n : ℤ)) 0 (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := leftPathHalf_bedge hc.hL hc.hR 0
  have h2 : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := h1
  have hb : bedge (shiftSeq ξ (n : ℤ)) 0 ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) := ⟨0, h1⟩
  obtain ⟨k0, hk0, hbV⟩ := betaEdgesHalf_lam hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ hb
  have hbk : lamId (shiftSeq ξ (n : ℤ)) k0 ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) := hk0 ▸ hb
  obtain ⟨i', hji, -⟩ := beta_edge_hat hc hbk
  have hhat : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') =
      lamId (shiftSeq ξ 0) (n + k0) := by rw [hatEdgeId_lam, hji]
  refine ⟨i', by rw [hji, ← hk0]; exact h2, by rw [hatEdgeId_lam, hji], ?_, ?_⟩
  · obtain ⟨jL, jR, hL', hR'⟩ := faces_of_exh hc.hO ((n : ℤ) + (k0 : ℤ))
    have hseed : jL ∈ LeftFacesPlane ξ (betaLSet ξ (n : ℤ) ∪ betaVSet ξ (n : ℤ)) :=
      leftFace_seed (Or.inr hbV) hL'
    obtain ⟨hnj, -⟩ := leftFaces_gt hc.hO hc.hV hc.hA hc.h213 hseed
    have hh := faceSidePlane_to_half ξ (n : ℤ) k0 false (show faceSidePlane ξ ((n : ℤ) + (k0 : ℤ)) false = some jL from hL') hnj
    rw [hhat]
    exact ⟨_, ⟨(jL - (n : ℤ)).toNat, ⟨_, hbk, _, hh, ReflTransGen.refl⟩, rfl⟩, false,
      faceSide_prime_to_half0 hh⟩
  · rw [hhat, edgeEnd_lam_false]
    congr 1
    have t1 := (leftOutHalf_spec _ (h2.trans (congrArg some hk0))).2
    rw [edgeEnd_lam_false] at t1
    have := Option.some.inj t1
    exact (endId0_iff ξ n k0 0 false false).2 (by simpa using this)


end BipolarBusemann.Internal.Section4

end
