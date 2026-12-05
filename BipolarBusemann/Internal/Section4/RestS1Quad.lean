module

public import BipolarBusemann.Internal.Section4.RestS1Dict
public import BipolarBusemann.Internal.Section4.RestS1Plane
import BipolarBusemann.Internal.Section4.Lemma45SideGeod
import BipolarBusemann.Internal.Section4.Lemma45BallHat
import BipolarBusemann.Internal.Section4.BdLeakAe
import BipolarBusemann.Internal.Section4.BR2QAe
import BipolarBusemann.Internal.Section4.CompareBase

/-!
# Packet S-1, S4: the class of a closed side of the quadrant geodesic is a plane sub-ball

`ae_qSide_quad_eq_planeSub`: almost surely, for all `n = τ_k`, the class `qSideMap` of either closed side of the
q-most geodesic `P̂` of the quadrant `M̂_{n,∞}(ξ)` is `planeSubBall ξ (sideTimes ξ n left xdp side) ∅
(sideRoot ξ n left xdp)`.  Route: `ae_qGeod_hat` (existence of `P̂`), `ae_ball_hat` (quadrant to the half-plane at
shift `0`), `ballOfSub_zero_eq_planeSubBall` (half-plane at shift `0` to the plane), and the dictionary
`hatEdgeId_lam` / `quadTime_lamId`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

/-- (S4) the class of a closed side of the quadrant geodesic is a plane sub-ball (generalises `bh_hatMap`). -/
theorem ae_qSide_quad_eq_planeSub (W : Weights) (xdp : XDPKind) (left : Bool) (side : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, ∀ n : ℕ, tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left xdp side (Zhat (shiftSeq ξ (n : ℤ))) 0 =
        planeSubBall ξ (sideTimes ξ n left xdp side) ∅ (sideRoot ξ n left xdp) := by
  filter_upwards [ae_qGeod_hat W xdp left, ae_ball_hat W xdp left, ae_beadGood_hat_tau W,
    ae_goodSeq_all W] with ξ hg hB hbg hGood k n hn
  obtain ⟨q, hq0, hqq, -⟩ := hg (k : ℤ) n hn
  have hbgn := hbg (k : ℤ) n hn
  have hact : ∀ e ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side,
      ∃ i, lamId (Zhat (shiftSeq ξ (n : ℤ))) i = e := fun e he =>
    sideEdges_active hbgn hqq.1 side e he
  obtain ⟨i0, hi0⟩ : ∃ i, lamId (Zhat (shiftSeq ξ (n : ℤ))) i = q 0 :=
    hact _ (Or.inl ⟨0, rfl⟩)
  have e1 : qSideMap left xdp side (Zhat (shiftSeq ξ (n : ℤ))) 0 =
      ballOfSub (Zhat (shiftSeq ξ (n : ℤ))) (SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side)
        ∅ (q 0) := by
    unfold qSideMap
    rw [hq0]
    simp only [Option.bind_some]
  rw [e1, ← hB (k : ℤ) n hn q hqq side]
  have hroot : hatEdgeId ξ n (q 0) =
      lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i0) := by
    rw [← hi0]; exact hatEdgeId_lam ξ n i0
  rw [hroot]
  have hD : ∀ e ∈ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side,
      IsActiveEdge (shiftSeq ξ 0) e := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := hact e he
    exact ⟨_, (hatEdgeId_lam ξ n i).symm⟩
  have hmem : lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i0) ∈
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side :=
    ⟨q 0, Or.inl ⟨0, rfl⟩, hroot⟩
  rw [ballOfSub_zero_eq_planeSubBall (hGood 0) _ hD hmem]
  have hT : {t : ℤ | ∃ j : ℕ, (j : ℤ) = t ∧ lamId (shiftSeq ξ 0) j ∈
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side} =
      sideTimes ξ n left xdp side := by
    ext t
    constructor
    · rintro ⟨j, rfl, e, he, hje⟩
      obtain ⟨i, rfl⟩ := hact e he
      rw [hatEdgeId_lam] at hje
      have := lamId_inj _ hje.symm
      refine ⟨q, hq0, _, he, ?_⟩
      rw [quadTime_lamId, this]
      push_cast
      rfl
    · rintro ⟨p, hp, e, he, hte⟩
      rw [hq0] at hp
      obtain rfl := Option.some.inj hp
      obtain ⟨i, rfl⟩ := hact e he
      rw [quadTime_lamId] at hte
      obtain rfl := Option.some.inj hte
      refine ⟨n + jdict (shiftSeq ξ (n : ℤ)) i, by push_cast; rfl, _, he, ?_⟩
      exact (hatEdgeId_lam ξ n i)
  have hR : sideRoot ξ n left xdp = ((n + jdict (shiftSeq ξ (n : ℤ)) i0 : ℕ) : ℤ) := by
    unfold sideRoot
    rw [hq0]
    simp only
    rw [← hi0, quadTime_lamId]
    push_cast
    rfl
  rw [hT, hR]

end BipolarBusemann.Internal.Section4
