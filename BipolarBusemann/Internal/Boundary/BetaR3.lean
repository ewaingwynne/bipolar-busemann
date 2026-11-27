module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLR

/-!
# Lemma 2.13, boundaries: (R3) (packet IN4)

`⋃_j lrTimes ξ n j = {n} ∪ {β^R_n(k)}`: the `i`-th edge of `LR (stage ξ n j)` has the time of the
`(i-1)`-st edge of `UR (stage ξ a (n-a))` for `a ≪ 0` (both are the first hitting time of `-i` by `R`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem lr_time (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) {i : ℕ} (hi : 1 ≤ i) {t : ℤ}
    (hb : ∀ᶠ a in atBot, urT ξ n a (i - 1) = some t) {j e : ℕ}
    (he : (stage ξ n j).LR[i]? = some e) : planeEdgeTime ξ n j e = some t := by
  have hil : i < (stage ξ n j).LR.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨T, hTj, h1, h2, h3⟩ := lr_hit ξ n j i hil
  rw [he] at h1
  obtain rfl : e = lamId (shiftSeq ξ n) T := Option.some.inj h1
  rw [planeEdgeTime_of_some (edgeTime_lamId _ hTj)]
  obtain ⟨a₀, han₀, ha₀⟩ := ur_length_large ξ hO n (i - 1)
  obtain ⟨a, ha, han⟩ := (hb.and (eventually_le_atBot n)).exists
  set N := (n - a).toNat with hN
  set ζ' := shiftSeq ξ a with hζ'
  unfold urT at ha
  obtain ⟨e', he', hev⟩ := Option.bind_eq_some_iff.mp ha
  have hUR : e' ∈ (stage ξ a N).UR := List.mem_of_getElem? he'
  have heN : e' < (stageN ζ' N).E.length := stage_ur_lt ξ a N e' hUR
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_of_evLim_eq_some hev)
  obtain ⟨i1, hki, hti⟩ := exists_of_planeEdgeTime (hK K le_rfl)
  obtain ⟨hiK, hli⟩ := edgeTime_some ζ' hki
  have hNi : N < i1 := by
    by_contra hcon
    have h1 := stageN_present ζ' (show i1 ≤ N by omega) (lamId_lt ζ' i1) (lamId_present ζ' i1)
    rw [hli] at h1
    rw [stage_ur_missing ξ a N e' hUR] at h1
    exact absurd h1 (by simp)
  have hhit := ur_hit ζ' (p := i - 1) (e := e') (k := i1) he' hNi hli
  have hZ : ∀ m : ℕ, (ZwalkN ζ' (N + m)).2 - (ZwalkN ζ' N).2 =
      (ZwalkN (shiftSeq ξ n) m).2 := by
    intro m
    rw [zwalkN_R, zwalkN_R, zwalkN_R]
    have e1 : a + ((N + m : ℕ) : ℤ) = n + m := by omega
    have e2 : a + (N : ℤ) = n := by omega
    rw [e1, e2]; ring
  have hT' : T = i1 - N := by
    have hA := hhit.1
    have hB := hhit.2
    have hA' : (ZwalkN (shiftSeq ξ n) (i1 - N)).2 = -(i : ℤ) := by
      rw [← hZ (i1 - N), show N + (i1 - N) = i1 by omega]
      rw [hA]; omega
    rcases lt_trichotomy T (i1 - N) with hlt | heq | hgt
    · exfalso
      have := hB (N + T) (by omega) (by omega)
      rw [hZ T, h2] at this
      have : ((i - 1 : ℕ) : ℤ) = i - 1 := by omega
      omega
    · exact heq
    · exfalso
      have := h3 (i1 - N) hgt
      omega
  rw [hti]
  congr 1
  omega

theorem bdy_R3 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    {t | ∃ j : ℕ, t ∈ lrTimes ξ n j} = {t | t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t} := by
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, e, heLR, hpt⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem heLR
    by_cases hi0 : i = 0
    · subst hi0
      left
      obtain ⟨T, hTj, h1, h2, h3⟩ := lr_hit ξ n j 0 (List.getElem?_eq_some_iff.mp hi).1
      rw [hi] at h1
      obtain rfl : e = lamId (shiftSeq ξ n) T := Option.some.inj h1
      have hT0 : T = 0 := by
        by_contra hne
        have := h3 0 (by omega)
        simp [ZwalkN] at this
      subst hT0
      rw [planeEdgeTime_of_some (edgeTime_lamId _ hTj)] at hpt
      simpa using hpt.symm
    · right
      obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO n (i - 1)
      have := lr_time ξ hO n (i := i) (by omega) h2 hi
      rw [this] at hpt
      have hh := Option.some.inj hpt
      subst hh
      refine ⟨⟨i, by omega⟩, ?_⟩
      simpa [betaR] using h1
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, 0, zero_mem_LR ξ t 0, by
        have h0 := edgeTime_lamId (shiftSeq ξ t) (Nat.zero_le 0)
        rw [bdy_lamId_zero] at h0
        simp [planeEdgeTime, h0]⟩
    · obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO n ((k : ℕ) - 1)
      have hk' : betaR ξ n k = some t' := by simpa [betaR] using h1
      rw [hk'] at hk
      have : t' = t := Option.some.inj hk
      subst this
      -- an index `j` with `|LR| > k`
      obtain ⟨j', hnj, hj'⟩ := exists_ge_le (fun j => (Zwalk ξ j).2) hO.infR_pos n
        ((Zwalk ξ n).2 - (k : ℕ))
      set j := (j' - n).toNat with hj
      have hlen := (lemma_2_7_lengths ξ n j).2.1
      have hmem : j' ∈ Finset.Icc n (n + (j : ℤ)) := by
        rw [Finset.mem_Icc]; omega
      have hinf := Finset.inf'_le (fun j => (Zwalk ξ j).2) hmem
      have hlt : (k : ℕ) < (stage ξ n j).LR.length := by omega
      refine ⟨j, (stage ξ n j).LR[(k : ℕ)], List.getElem_mem hlt, ?_⟩
      exact lr_time ξ hO n (i := k) k.pos h2 (List.getElem?_eq_getElem hlt)

end BipolarBusemann

end
