module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverComplete
public import BipolarBusemann.Internal.Section4.RecoverPhi
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab5
public import BipolarBusemann.Frozen.Local.ballOfHalf

/-!
# Half-plane recovery (packet W1): `Φ̂ (ballOfHalf ζ) = ζ`

`phiHalf_ballOfHalf`: if `BeadGood ζ` (which holds almost surely under every quadrant law started at `0`) and
`ballOfHalf ζ = some x`, then `PhiHalf x = some ζ`.  The radius-`ρ` ball of `x` is the ball of the
rooted flagged rotation system `halfA ζ m` of every large cut stage `m`; `CondH` is sound on these
(`condH_sound`) and complete (`condH_complete`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

/-- The radius-`ρ` ball of `ballOfHalf ζ` is that of `halfA ζ m` for all large cut stages `m`. -/
theorem ballOfHalf_ball (hg : BeadGood ζ) {x : LocalMap} (hx : ballOfHalf ζ = some x) (ρ : ℕ) :
    ∃ M : ℕ, ∀ m, IsCut ζ m → M ≤ m → ballCls (halfA ζ m) ρ = x.1 ρ := by
  have h0 : edgeEnd ζ (lamId ζ 0) false = some 0 := by
    have hl : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    rw [hl]
    have he : (0 : ℕ) < (stageN ζ 0).E.length := by
      simp [stageN, KState.init]
    rw [edgeEnd_tail_eq ζ he]
    have := endId_zero_false ζ
    simp [endId, stageN, KState.init, KState.active, KState.edge]
  obtain ⟨x', hx', hball⟩ := ballOfSub_spec hg Set.univ (e0 := lamId ζ 0) (Set.mem_univ _) h0
  have hxx : x' = x := by
    have : ballOfSub ζ Set.univ ∅ (lamId ζ 0) = some x := hx
    rw [hx'] at this
    exact Option.some.inj this
  subst hxx
  obtain ⟨M, hM⟩ := hball ρ
  refine ⟨M, fun m hc hm => ?_⟩
  exact hM m hc hm _ (halfA ζ m) (kRF_ksub (KState.good_stageN ζ m) (halfDart ζ m 0 (Nat.zero_le _)))

theorem condN_sound (hg : BeadGood ζ) {x : LocalMap} (hx : ballOfHalf ζ = some x) {ρ n : ℕ} {s : Step}
    (h : CondN ρ n (x.1 ρ) s) : s = ζ n := by
  obtain ⟨M, hM⟩ := ballOfHalf_ball hg hx ρ
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max M (n + 2))
  have hb := hM m hc (le_trans (le_max_left _ _) hm)
  rw [← hb, condN_ballCls_iff] at h
  exact condH_sound (presentAll_cut hg.1 hc.1) (le_trans (le_max_right _ _) hm) h

theorem condN_complete (hg : BeadGood ζ) {x : LocalMap} (hx : ballOfHalf ζ = some x) (n : ℕ) :
    ∃ ρ, CondN ρ n (x.1 ρ) (ζ n) := by
  obtain ⟨ρ, M₀, hρ⟩ := condH_complete hg n
  obtain ⟨M, hM⟩ := ballOfHalf_ball hg hx ρ
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max M M₀)
  refine ⟨ρ, ?_⟩
  rw [← hM m hc (le_trans (le_max_left _ _) hm), condN_ballCls_iff]
  exact hρ m hc (le_trans (le_max_right _ _) hm)

/-- **Recovery of the quadrant walk from the half-plane map, step by step.** -/
theorem phiHAt_ballOfHalf (hg : BeadGood ζ) {x : LocalMap} (hx : ballOfHalf ζ = some x) (n : ℕ) :
    PhiHAt n x = some (ζ n) := by
  classical
  have hex := condN_complete hg hx n
  rw [PhiHAt_eq_some_iff]
  refine ⟨Nat.find hex, Nat.find_spec hex, fun ρ' hρ' ⟨s', hs'⟩ => ?_⟩
  have := condN_sound hg hx hs'
  subst this
  exact Nat.find_min hex hρ' hs'

/-- **WR for the quadrant map.**  `Φ̂ (ballOfHalf ζ) = ζ`. -/
theorem phiHalf_ballOfHalf (hg : BeadGood ζ) {x : LocalMap} (hx : ballOfHalf ζ = some x) :
    PhiHalf x = some ζ :=
  (PhiHalf_eq_some_iff x ζ).2 (PhiHT_eq_of_PhiHAt (phiHAt_ballOfHalf hg hx))

end BipolarBusemann.Internal.Section4.Recover

end

end
