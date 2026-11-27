module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallWindow
public import BipolarBusemann.Frozen.Local.ballOfPlane
public import BipolarBusemann.Frozen.Local.LocalMap_ball

/-!
# Lemma DC (ii): the ball of the whole-plane map on `G_{K,r}` (packet LL-B2)

* `gev_mono`: `G_{K,r}` is monotone in `K`, and the window ball does not change;
* `ballOfPlane_ball_eq`: if `ballOfPlane ξ 0 = some x` and `ξ ∈ GEv K r` then
  `x.ball r = BFun K r ξ` (no almost-sure qualifier);
* `ballOfPlane_eq_some_of_GEv`: if `ξ ∈ GEv (K r) r` for every `r` (for some `K r`), then
  `ballOfPlane ξ 0 ≠ none`, and its ball of radius `r` is `BFun (K r) r ξ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Ball

open KState Filter

theorem gev_mono (ξ : ℤ → Step) {K K' r : ℕ} (hKK' : K ≤ K') (hG : ξ ∈ GEv K r) :
    ξ ∈ GEv K' r ∧ BFun K' r ξ = BFun K r ξ := by
  obtain ⟨π, ψ, hL, hinj, hlam⟩ := exists_loc_embed ξ (a := -(K : ℤ)) (a' := -(K' : ℤ))
    (k := 2 * K) (k' := 2 * K') (by omega) (by omega)
  have hG' : GS (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)
      (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)) r := (GS_stage_iff ξ _ K r).2 hG
  have hroot : (rootFin (shiftSeq ξ (-(K' : ℤ))) (2 * K') K' (by omega)).1 =
      pD π (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)).1 := by
    show 2 * lamId (shiftSeq ξ (-(K' : ℤ))) K' = pD π (2 * lamId (shiftSeq ξ (-(K : ℤ))) K)
    rw [pD_fwd, hlam K (by omega)]
    have e : ((-(K : ℤ)) - -(K' : ℤ)).toNat + K = K' := by omega
    rw [e]
  refine ⟨?_, ?_⟩
  · exact (GS_stage_iff ξ _ K' r).1 (gs_of_loc (good_stage ξ _ _) (good_stage ξ _ _) hL _ _ hroot r hG')
  · have := ballCls_kRF_eq_of_loc (good_stage ξ _ _) (good_stage ξ _ _) hL hinj _ _ hroot r hG'
    have h1 := BS_stage_eq ξ (-(K : ℤ)) K r
    have h2 := BS_stage_eq ξ (-(K' : ℤ)) K' r
    exact h2.symm.trans (this.trans h1)

theorem eventually_iff_of_GEv (ξ : ℤ → Step) {K r : ℕ} (hG : ξ ∈ GEv K r) (c : BallClass) :
    (∀ᶠ a in atBot, ∀ᶠ k in atTop,
      IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (0 - a).toNat) c) ↔
      c = BFun K r ξ := by
  constructor
  · intro h
    obtain ⟨a, ha, hk⟩ := ((eventually_le_atBot (-(K : ℤ))).and h).exists
    obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop ((K - a).toNat)).and hk).exists
    exact (dc_stage ξ hG ha (by omega) c).1 hk2
  · rintro rfl
    filter_upwards [eventually_le_atBot (-(K : ℤ))] with a ha
    filter_upwards [eventually_ge_atTop ((K - a).toNat)] with k hk
    exact (dc_stage ξ hG ha (by omega) _).2 rfl

theorem exists_mem_localOfRel {R : ℕ → BallClass → Prop} {x : LocalMap}
    (hx : localOfRel R = some x) : ∀ r, R r (x.1 r) := by
  classical
  unfold localOfRel at hx
  by_cases h : ∃! y : LocalMap, ∀ r, R r (y.1 r)
  · rw [dif_pos h] at hx
    have := h.choose_spec.1
    rw [Option.some.inj hx] at this
    exact this
  · rw [dif_neg h] at hx
    exact absurd hx (by simp)

/-- **Lemma DC (ii).**  On `G_{K,r}`, the radius-`r` ball of the whole-plane map is `B(ξ|window)`. -/
theorem ballOfPlane_ball_eq (ξ : ℤ → Step) {K r : ℕ} (hG : ξ ∈ GEv K r) {x : LocalMap}
    (hx : ballOfPlane ξ 0 = some x) : x.ball r = BFun K r ξ := by
  have := exists_mem_localOfRel hx r
  exact (eventually_iff_of_GEv ξ hG _).1 this

theorem ballOfPlane_eq_some_of_GEv (ξ : ℤ → Step) (K : ℕ → ℕ) (hG : ∀ r, ξ ∈ GEv (K r) r) :
    ∃ x, ballOfPlane ξ 0 = some x ∧ ∀ r, x.ball r = BFun (K r) r ξ := by
  classical
  have hrel : ∀ r, RestrictRel r (BFun (K r) r ξ) (BFun (K (r + 1)) (r + 1) ξ) := by
    intro r
    set M := max (K r) (K (r + 1))
    have h1 := gev_mono ξ (le_max_left (K r) (K (r + 1))) (hG r)
    have h2 := gev_mono ξ (le_max_right (K r) (K (r + 1))) (hG (r + 1))
    refine ⟨Fin (2 * (stage ξ (-(M : ℤ)) (2 * M)).E.length), inferInstance, inferInstance,
      kRF (stage ξ (-(M : ℤ)) (2 * M)) (good_stage ξ _ _)
        (rootFin (shiftSeq ξ (-(M : ℤ))) (2 * M) M (by omega)), ?_, ?_⟩
    · rw [← h1.2]
      exact BS_stage_eq ξ (-(M : ℤ)) M r
    · rw [← h2.2]
      exact BS_stage_eq ξ (-(M : ℤ)) M (r + 1)
  let x0 : LocalMap := ⟨fun r => BFun (K r) r ξ, hrel⟩
  have hex : ∃! y : LocalMap, ∀ r, (∀ᶠ a in atBot, ∀ᶠ k in atTop,
      IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (0 - a).toNat) (y.1 r)) := by
    refine ⟨x0, fun r => (eventually_iff_of_GEv ξ (hG r) _).2 rfl, fun y hy => ?_⟩
    apply Subtype.ext
    funext r
    exact (eventually_iff_of_GEv ξ (hG r) _).1 (hy r)
  have hsome : ballOfPlane ξ 0 = some x0 := by
    unfold ballOfPlane localOfRel
    rw [dif_pos hex]
    congr 1
    exact hex.unique hex.choose_spec.1 (fun r => (eventually_iff_of_GEv ξ (hG r) _).2 rfl)
  exact ⟨x0, hsome, fun r => rfl⟩

end Internal.LocalLimit.Ball

end BipolarBusemann

end
