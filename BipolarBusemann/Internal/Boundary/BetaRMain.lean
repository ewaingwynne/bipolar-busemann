module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaR

/-!
# Lemma 2.13, boundaries: `β^R` along `UR`, and (U3) (packet IN4)
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem endId_of_lamId (ζ : ℕ → Step) {N i e : ℕ} (hNi : N ≤ i)
    (heN : e < (stageN ζ N).E.length) (hli : lamId ζ i = e) :
    endId ζ i true = ((stageN ζ N).edge e).head := by
  rw [endId_eq_edge_ends ζ (le_refl i) true, hli]
  simp only [if_true]
  exact (stageN_edge_ends ζ hNi heN).2

theorem stage_ur_lt (ξ : ℤ → Step) (a : ℤ) (N e : ℕ) (h : e ∈ (stage ξ a N).UR) :
    e < (stageN (shiftSeq ξ a) N).E.length :=
  (inv_stage ξ a N).wf.lt e (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))

theorem stage_ur_missing (ξ : ℤ → Step) (a : ℤ) (N e : ℕ) (h : e ∈ (stage ξ a N).UR) :
    ((stageN (shiftSeq ξ a) N).edge e).missing = true :=
  (inv_stage ξ a N).wf.ur e h

theorem rightOutPlane_zero (ξ : ℤ → Step) (n : ℤ) {t' : ℤ}
    (ht' : ∀ᶠ a in atBot, urT ξ n a 0 = some t') : rightOutPlane ξ n true = some t' := by
  unfold rightOutPlane
  rw [planeLim_eq_evLimBot]
  apply evLimBot_of_eventually
  filter_upwards [ht', eventually_le_atBot n] with a ha han
  rw [if_pos han]
  unfold urT at ha
  obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp ha
  set N := (n - a).toNat with hN
  have hUR : e ∈ (stage ξ a N).UR := List.mem_of_getElem? he
  apply evLim_selTime_rightOut_ur ξ a n (N := N) (e := e) (stage_ur_lt ξ a N e hUR)
    (stage_ur_missing ξ a N e hUR) _ hev
  have h0 := ur_chain_zero (inv_stage ξ a N) he
  show endId (shiftSeq ξ a) N true = ((stage ξ a N).edge e).tail
  rw [h0]; rfl

theorem rightOutPlane_next (ξ : ℤ → Step) (n : ℤ) (p : ℕ) {t t' : ℤ}
    (ht : ∀ᶠ a in atBot, urT ξ n a p = some t)
    (ht' : ∀ᶠ a in atBot, urT ξ n a (p + 1) = some t') : rightOutPlane ξ t true = some t' := by
  unfold rightOutPlane
  rw [planeLim_eq_evLimBot]
  apply evLimBot_of_eventually
  filter_upwards [ht, ht', eventually_le_atBot n] with a ha ha' han
  unfold urT at ha ha'
  obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨e', he', hev'⟩ := Option.bind_eq_some_iff.mp ha'
  set N := (n - a).toNat with hN
  set ζ := shiftSeq ξ a with hζ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_of_evLim_eq_some hev)
  obtain ⟨i, hki, hti⟩ := exists_of_planeEdgeTime (hK K le_rfl)
  obtain ⟨hiK, hli⟩ := edgeTime_some ζ hki
  rw [if_pos (by omega)]
  have hUR : e ∈ (stage ξ a N).UR := List.mem_of_getElem? he
  have hUR' : e' ∈ (stage ξ a N).UR := List.mem_of_getElem? he'
  have heN : e < (stageN ζ N).E.length := stage_ur_lt ξ a N e hUR
  have hNi : N ≤ i := by
    by_contra hcon
    have h1 := stageN_present ζ (show i ≤ N by omega) (lamId_lt ζ i) (lamId_present ζ i)
    rw [hli] at h1
    rw [stage_ur_missing ξ a N e hUR] at h1
    exact absurd h1 (by simp)
  have hti' : t = a + (i : ℤ) := hti
  apply evLim_selTime_rightOut_ur ξ a t (N := N) (e := e') (stage_ur_lt ξ a N e' hUR')
    (stage_ur_missing ξ a N e' hUR') _ hev'
  have hc := ur_chain_get (inv_stage ξ a N) he he'
  have hidx : (t - a).toNat = i := by omega
  rw [hidx, endId_of_lamId ζ hNi heN hli]
  exact hc.symm

theorem betaR_ur (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ p : ℕ, ∃ t, rightPathPlane ξ p (n, true) = some t ∧ ∀ᶠ a in atBot, urT ξ n a p = some t := by
  intro p
  induction p with
  | zero =>
    obtain ⟨t, ht⟩ := urT_eventually ξ hO n 0
    exact ⟨t, rightOutPlane_zero ξ n ht, ht⟩
  | succ p ih =>
    obtain ⟨t, h1, h2⟩ := ih
    obtain ⟨t', ht'⟩ := urT_eventually ξ hO n (p + 1)
    refine ⟨t', ?_, ht'⟩
    rw [rightPathPlane_succ', h1]
    exact rightOutPlane_next ξ n p h2 ht'

/-- (U3). -/
theorem bdy_U3 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} = {t | ∃ k : ℕ+, betaR ξ n k = some t} := by
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, han, e, heUR, hev⟩
    obtain ⟨p, hp⟩ := List.getElem?_of_mem heUR
    obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO n p
    have hu : urT ξ n a p = some t := by simp [urT, hp, hev]
    obtain ⟨a', ha'1, ha'2⟩ := (h2.and (eventually_le_atBot a)).exists
    have := urT_prefix ξ n ha'2 han hu
    rw [ha'1] at this
    refine ⟨⟨p + 1, by omega⟩, ?_⟩
    have : t' = t := Option.some.inj this
    subst this
    simpa [betaR] using h1
  · rintro ⟨k, hk⟩
    obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO n ((k : ℕ) - 1)
    have hk' : betaR ξ n k = some t' := by simpa [betaR] using h1
    rw [hk'] at hk
    have : t' = t := Option.some.inj hk
    subst this
    obtain ⟨a, ha, han⟩ := (h2.and (eventually_le_atBot n)).exists
    refine ⟨a, han, ?_⟩
    unfold urT at ha
    obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨e, List.mem_of_getElem? he, hev⟩

end BipolarBusemann

end
