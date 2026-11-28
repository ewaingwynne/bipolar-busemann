module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallExhaust
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime
public import BipolarBusemann.Frozen.Local.localOfRel
public import BipolarBusemann.Frozen.Local.IsBallAtSub

/-!
# Plane sub-maps as `LocalMap` ball limits (packet BH2): definition and edge-time bookkeeping

`planeSubBall ξ E X root` is the class of the sub-map of the whole-plane map `M_{-∞,∞}` on the edges whose
times lie in `E`, with the edges of times in `X` flagged missing, rooted at the tail dart of `λ_root`: its
radius-`r` ball is the ball of the restriction of the stage `m_{a,a+k}` to the edges of times in `E`, for `a`
sufficiently negative and then `k` large.  (The plane analogue of `ballOfSub`, `ballOfPlane` being the case
of all edges.)

`planeEdgeTime_embed`: along a stage embedding, the time of a *present* edge is preserved.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

/-- The plane sub-map class on the edge times `E`, with the edge times `X` flagged missing, rooted at the tail
dart of `λ_root` (BH2). -/
def planeSubBall (ξ : ℤ → Step) (E X : Set ℤ) (root : ℤ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ a in Filter.atBot, ∀ᶠ k in Filter.atTop,
    IsBallAtSub r (stage ξ a k) {e | ∃ t ∈ E, planeEdgeTime ξ a k e = some t}
      {e | ∃ t ∈ X, planeEdgeTime ξ a k e = some t} (2 * lamId (shiftSeq ξ a) (root - a).toNat) c

namespace Internal.Section4

open KState Internal.LocalLimit.Ball

/-- The time of the edge `λ_i` of the stage `m_{a,a+k}`. -/
theorem planeEdgeTime_lamId (ξ : ℤ → Step) (a : ℤ) {k i : ℕ} (hi : i ≤ k) :
    planeEdgeTime ξ a k (lamId (shiftSeq ξ a) i) = some (a + (i : ℤ)) := by
  unfold planeEdgeTime edgeTime
  have : (List.range (k + 1)).find? (fun j => lamId (shiftSeq ξ a) j == lamId (shiftSeq ξ a) i) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, i, by simpa using Nat.lt_succ_of_le hi, by simp, fun j hj => ?_⟩
    have hne : j ≠ i := by omega
    have : lamId (shiftSeq ξ a) j ≠ lamId (shiftSeq ξ a) i := fun h => hne (lamId_inj _ h)
    simp [this]
  rw [this]; rfl

/-- Along a stage embedding, the plane time of a present edge is preserved. -/
theorem planeEdgeTime_embed (ξ : ℤ → Step) {a a' : ℤ} {k k' : ℕ} (h : a' ≤ a) (hk : a + k ≤ a' + k')
    {π : ℕ → ℕ}
    (hlam : ∀ t ≤ k, π (lamId (shiftSeq ξ a) t) = lamId (shiftSeq ξ a') ((a - a').toNat + t))
    {e : ℕ} (he : e < (stage ξ a k).E.length) (hpres : ((stage ξ a k).edge e).missing = false) :
    planeEdgeTime ξ a' k' (π e) = planeEdgeTime ξ a k e := by
  obtain ⟨i, hik, rfl⟩ := present_is_lam (shiftSeq ξ a) k e he hpres
  rw [planeEdgeTime_lamId ξ a hik, hlam i hik,
    planeEdgeTime_lamId ξ a' (show (a - a').toNat + i ≤ k' by omega)]
  congr 1
  omega

end Internal.Section4

end BipolarBusemann

end
