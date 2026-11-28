/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab4
public import BipolarBusemann.Frozen.Local.ballOfSub

/-!
# Prop 3.7, existence of the ball limits `ballOfSub` (packet G6b; G3)

`ballOfSub_spec`: for a good sample path `ζ`, an edge set `D` and an edge `e0 ∈ D` starting at the source
`0`, `ballOfSub ζ D ∅ e0` is `some x`, and the radius-`r` ball class of `x` is the class of the radius-`r`
ball of any restriction of any sufficiently late cut stage to `D`, rooted at the tail dart of `e0`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

theorem ball_indep (hg : BeadGood ζ) (r : ℕ) :
    ∃ M : ℕ, ∀ m m' : ℕ, IsCut ζ m → IsCut ζ m' → M ≤ m → M ≤ m' → ∀ (D : Set ℕ) (r0 : ℕ)
      {N N' : ℕ} {A : RFMap N} {A' : RFMap N'},
      (∀ k, r0 < 2 * (stageN ζ k).E.length → (stageN ζ k).vt r0 = 0) →
      KSub (stageN ζ m) D ∅ r0 A → KSub (stageN ζ m') D ∅ r0 A' → ballCls A r = ballCls A' r := by
  obtain ⟨M, hM⟩ := ball_stage_const hg r
  refine ⟨M, fun m m' hc hc' hm hm' D r0 N N' A A' h0 K K' => ?_⟩
  rcases le_total m m' with h | h
  · exact (hM m m' hc hm h D r0 (h0 m (by have := (K.e A.root).2.1; rw [K.root] at this; exact this)) K K').symm
  · exact hM m' m hc' hm' h D r0 (h0 m' (by have := (K'.e A'.root).2.1; rw [K'.root] at this; exact this)) K' K

theorem ballOfSub_spec (hg : BeadGood ζ) (D : Set ℕ) {e0 : ℕ} (hD : e0 ∈ D)
    (h0 : edgeEnd ζ e0 false = some 0) :
    ∃ x : LocalMap, ballOfSub ζ D ∅ e0 = some x ∧ ∀ r, ∃ M : ℕ, ∀ m, IsCut ζ m → M ≤ m →
      ∀ (N : ℕ) (A : RFMap N), KSub (stageN ζ m) D ∅ (2 * e0) A → ballCls A r = x.1 r := by
  have hvt : ∀ k, 2 * e0 < 2 * (stageN ζ k).E.length → (stageN ζ k).vt (2 * e0) = 0 := by
    intro k hk
    have he : e0 < (stageN ζ k).E.length := by omega
    rw [KState.vt_fwd]
    have := edgeEnd_tail_eq ζ he
    rw [h0] at this
    exact (Option.some.inj this).symm
  choose Mi hMi using fun r => ball_indep hg r
  choose Mc hMc using fun r => ball_stage_const hg r
  -- a good cut stage for radius `r`
  have hgood : ∀ r, ∃ m, IsCut ζ m ∧ max (Mi r) (max (Mc r) e0) ≤ m := fun r => by
    obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (Mi r) (max (Mc r) e0))
    exact ⟨m, hc, hm⟩
  choose mm hmc hmm using hgood
  have he0lt : ∀ m, IsCut ζ m → e0 ≤ m → e0 < (stageN ζ m).E.length := by
    intro m hc h
    rw [E_length_at_cut hg.1 hc.1]; omega
  have hex : ∀ r, ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN ζ (mm r)) D ∅ (2 * e0) A) := by
    intro r
    refine exists_ksub (KState.good_stageN ζ _) D ⟨?_, ?_⟩
    · have := he0lt (mm r) (hmc r) (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) (hmm r))
      omega
    · simpa using hD
  choose Nr Ar hKr using hex
  let c : ℕ → BallClass := fun r => ballCls (Ar r) r
  -- eventual value
  have hev : ∀ r, ∀ k, mm r ≤ k → IsBallAtSub r (stageN ζ k) D ∅ (2 * e0) (c r) := by
    intro r k hk
    have hlt : e0 < (stageN ζ k).E.length := lt_of_lt_of_le
      (he0lt (mm r) (hmc r) (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) (hmm r)))
      (KState.stageN_E_mono ζ hk)
    obtain ⟨N', A', hK'⟩ := exists_ksub (KState.good_stageN ζ k) D (r0 := 2 * e0) ⟨by omega, by simpa using hD⟩
    obtain ⟨K'⟩ := hK'
    obtain ⟨K⟩ := hKr r
    refine ⟨N', A', ⟨K'⟩, ?_⟩
    exact hMc r (mm r) k (hmc r) (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) (hmm r)) hk D
      (2 * e0) (hvt _ (by have := (K.e (Ar r).root).2.1; rw [K.root] at this; exact this)) K K'
  -- compatibility
  have hcls : ∀ r, ∀ m, IsCut ζ m → Mi r ≤ m → ∀ (N : ℕ) (A : RFMap N), KSub (stageN ζ m) D ∅ (2 * e0) A →
      ballCls A r = c r := by
    intro r m hc hm N A K
    obtain ⟨K1⟩ := hKr r
    exact hMi r m (mm r) hc (hmc r) hm (le_trans (le_max_left _ _) (hmm r)) D (2 * e0) hvt K K1
  have hrel : ∀ r, RestrictRel r (c r) (c (r + 1)) := by
    intro r
    -- a common cut stage
    obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (Mi r) (max (Mi (r + 1)) (max (Mc r) e0)))
    have hlt := he0lt m hc (le_trans (le_max_right _ _ |>.trans (le_max_right _ _) |>.trans (le_max_right _ _)) hm)
    obtain ⟨N, A, hKne⟩ := exists_ksub (KState.good_stageN ζ m) D (r0 := 2 * e0)
      ⟨by omega, by simpa using hD⟩
    obtain ⟨K⟩ := hKne
    refine ⟨Fin N, inferInstance, inferInstance, A, ?_, ?_⟩
    · exact hcls r m hc (le_trans (le_max_left _ _) hm) N A K
    · exact hcls (r + 1) m hc (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hm) N A K
  let x : LocalMap := ⟨c, hrel⟩
  have hx : ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D ∅ (2 * e0) (x.1 r)) := fun r =>
    Filter.eventually_atTop.2 ⟨mm r, fun k hk => hev r k hk⟩
  have huniq : ∀ y : LocalMap, (∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D ∅ (2 * e0) (y.1 r))) →
      y = x := by
    intro y hy
    apply Subtype.ext
    funext r
    obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := (((hx r).and (hy r)).and (Filter.eventually_ge_atTop (mm r))).exists
    obtain ⟨N1, A1, ⟨K1⟩, e1⟩ := hk1
    obtain ⟨N2, A2, ⟨K2⟩, e2⟩ := hk2
    obtain ⟨K⟩ := hKr r
    have hroot : (stageN ζ (mm r)).vt (2 * e0) = 0 :=
      hvt _ (by have := (K.e (Ar r).root).2.1; rw [K.root] at this; exact this)
    have h1 := hMc r (mm r) k (hmc r) (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) (hmm r))
      hk3 D (2 * e0) hroot K K1
    have h2 := hMc r (mm r) k (hmc r) (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) (hmm r))
      hk3 D (2 * e0) hroot K K2
    rw [← e2, h2, ← h1, e1]
  have hex1 : ∃! y : LocalMap, ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D ∅ (2 * e0) (y.1 r)) :=
    ⟨x, hx, huniq⟩
  refine ⟨x, ?_, fun r => ⟨Mi r, fun m hc hm N A K => hcls r m hc hm N A K⟩⟩
  unfold ballOfSub localOfRel
  rw [dif_pos hex1]
  congr 1
  exact hex1.unique hex1.choose_spec.1 hx

end BipolarBusemann.Internal.Quadrant

end
