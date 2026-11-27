module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaRBase

/-!
# Lemma 2.13, boundaries: `β^R` is the sequence of the times of `UR` (packet IN4, (U3))

For `OscZ ξ`: `betaR ξ n (p+1) = some t_p` where `t_p = lim_{a → -∞}` of the activation time of the
`p`-th edge of `UR (stage ξ a (n-a))`, and `(U3)`:
`⋃_{a ≤ n} urTimes ξ a (n-a) = {t | ∃ k, betaR ξ n k = some t}`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem rightPathPlane_succ' (ξ : ℤ → Step) (j : ℕ) :
    ∀ p : ℤ × Bool, rightPathPlane ξ (j + 1) p =
      (rightPathPlane ξ j p).bind fun t => rightOutPlane ξ t true := by
  induction j with
  | zero => intro p; simp [rightPathPlane]
  | succ j ih =>
    intro p
    change (rightOutPlane ξ p.1 p.2).bind (fun t => rightPathPlane ξ (j + 1) (t, true)) =
      ((rightOutPlane ξ p.1 p.2).bind fun t => rightPathPlane ξ j (t, true)).bind _
    cases rightOutPlane ξ p.1 p.2 with
    | none => rfl
    | some t => simp only [Option.bind_some]; exact ih (t, true)

/-- KR on the selection times: at the tail of an edge of `UR` the selection time of the rightmost
outgoing edge converges to the activation time of that edge. -/
theorem evLim_selTime_rightOut_ur (ξ : ℤ → Step) (a j : ℤ) {N e : ℕ} {t : ℤ}
    (heN : e < (stageN (shiftSeq ξ a) N).E.length)
    (hmiss : ((stageN (shiftSeq ξ a) N).edge e).missing = true)
    (hv : endId (shiftSeq ξ a) (j - a).toNat true = ((stageN (shiftSeq ξ a) N).edge e).tail)
    (hact : evLim (fun k => planeEdgeTime ξ a k e) = some t) :
    evLim (fun m => selTime KState.rightOut ξ a m j true) = some t := by
  set ζ := shiftSeq ξ a with hζ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_of_evLim_eq_some hact)
  obtain ⟨i, hki, ht⟩ := exists_of_planeEdgeTime (hK K le_rfl)
  obtain ⟨hiK, hli⟩ := edgeTime_some ζ hki
  have hNi : N < i := by
    by_contra hcon
    have h1 := stageN_present ζ (show i ≤ N by omega) (lamId_lt ζ i) (lamId_present ζ i)
    rw [hli] at h1
    rw [h1] at hmiss
    exact absurd hmiss (by simp)
  have hr := rightOut_after_activation ζ hNi heN hli
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨i, fun m hm => ?_⟩
  unfold selTime
  change ((KState.rightOut (stageN ζ m) _).bind _) = _
  rw [hv, hr m hm]
  simp only [Option.bind_some]
  rw [← hli, edgeTime_lamId ζ hm]
  simp [ht]

end BipolarBusemann

end
