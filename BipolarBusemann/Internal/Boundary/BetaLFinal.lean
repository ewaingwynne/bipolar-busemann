module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLMain

/-!
# Lemma 2.13, boundaries: (B4), (E3), (L3) (packet IN4)
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem betaL_eq (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) (k : ℕ+) :
    ∃ t, betaL ξ n k = some t ∧ ∀ᶠ a in atBot, ulT ξ n a (k : ℕ) = some t := by
  obtain ⟨t, h1, h2⟩ := betaL_ul ξ hO n ((k : ℕ) - 1)
  have hk : (k : ℕ) - 1 + 1 = (k : ℕ) := by have := k.pos; omega
  rw [hk] at h2
  exact ⟨t, by simpa [betaL] using h1, h2⟩

/-- (B4). -/
theorem bdy_B4 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) : ∀ k : ℕ+, ∃ t : ℤ, betaL ξ n k = some t :=
  fun k => by obtain ⟨t, h1, -⟩ := betaL_eq ξ hO n k; exact ⟨t, h1⟩

/-- (E3). -/
theorem bdy_E3 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ k : ℕ+, ∀ t : ℤ, betaL ξ n k = some t → ∀ᶠ a in atBot,
      ((stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind
        (planeEdgeTime ξ a (n - a).toNat) = some t := by
  intro k t ht
  obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO n k
  rw [h1] at ht
  have : t' = t := Option.some.inj ht
  subst this
  exact h2

/-- (L3). -/
theorem bdy_L3 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    {t | ∃ a ≤ n, t ∈ ulTimes ξ a (n - a).toNat} =
      {t | t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t} := by
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, han, e, heUL, hpt⟩
    have : e ∈ (stage ξ a (n - a).toNat).UL.reverse := by simpa using heUL
    obtain ⟨k, hk⟩ := List.getElem?_of_mem this
    have hu : ulT ξ n a k = some t := by simp [ulT, hk, hpt]
    by_cases hk0 : k = 0
    · subst hk0
      left
      rw [ulT_zero ξ han] at hu
      exact (Option.some.inj hu).symm
    · right
      obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO n ⟨k, by omega⟩
      obtain ⟨a', ha'1, ha'2⟩ := (h2.and (eventually_le_atBot a)).exists
      have := ulT_prefix ξ n ha'2 han hu
      simp only [PNat.mk_coe] at ha'1
      rw [ha'1] at this
      have : t' = t := Option.some.inj this
      subst this
      exact ⟨⟨k, by omega⟩, h1⟩
  · rintro (rfl | ⟨k, hk⟩)
    · refine ⟨t, le_rfl, ?_⟩
      have h0 : (t - t).toNat = 0 := by omega
      rw [h0]
      have := active_mem_ulTimes ξ t 0
      simpa using this
    · obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO n k
      rw [h1] at hk
      have : t' = t := Option.some.inj hk
      subst this
      obtain ⟨a, ha, han⟩ := (h2.and (eventually_le_atBot n)).exists
      refine ⟨a, han, ?_⟩
      unfold ulT at ha
      obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp ha
      exact ⟨e, by simpa using List.mem_of_getElem? he, hev⟩

end BipolarBusemann

end
