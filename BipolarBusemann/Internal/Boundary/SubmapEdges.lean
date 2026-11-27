module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SubmapFaces

/-!
# Lemma 2.13, submap: (F3) and (F4) (packet IN6)

The edge sets of the two halves.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- (F3). -/
theorem edges_right_eq {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t) ∨
      ((¬ ∃ k : ℕ+, betaL ξ n k = some t) ∧ ∃ j ∈ LeftFacesPlane ξ (pathTimes ξ n),
        faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} := by
  ext t
  simp only [Set.mem_setOf_eq]
  obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t
  have hTD := time_dictionary hL hR
  have hF1 := leftFacesPlane_eq hO n
  have hS := straddle_iff hO n t jL jR hL hR
  constructor
  · intro hnt
    by_cases hP : t ∈ pathTimes ξ n
    · rcases hP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl (Or.inl rfl)
      · exact absurd (betaL_lt hO n k t hk) (by omega)
      · exact Or.inl (Or.inr ⟨k, hk⟩)
    · right
      have : ¬ (jR ≤ n ∧ n < jL) := fun h => hP (hS.mp h)
      have hjR : n < jR := by omega
      refine ⟨fun ⟨k, hk⟩ => by have := betaL_lt hO n k t hk; omega, jR, ?_, Or.inr hR⟩
      rw [hF1]
      exact ⟨hjR, hTD.2.2.2⟩
  · rintro (h | ⟨hb, j, hj, hj'⟩)
    · rcases h with rfl | ⟨k, hk⟩
      · exact le_rfl
      · exact (betaR_gt hO n k t hk).le
    · rw [hF1] at hj
      obtain ⟨hnj, -⟩ := hj
      by_contra hlt
      rcases hj' with h | h
      · rw [hL] at h
        have := Option.some.inj h
        subst this
        have hp := hS.mp ⟨by omega, hnj⟩
        rcases hp with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
        · omega
        · exact hb ⟨k, hk⟩
        · have := betaR_gt hO n k t hk; omega
      · rw [hR] at h
        have := Option.some.inj h
        subst this
        omega

/-- (F4). -/
theorem edges_left_eq {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t) ∨
      ((¬ ∃ k : ℕ+, betaR ξ n k = some t) ∧ ∃ j ∈ RightFacesPlane ξ (pathTimes ξ n),
        faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} := by
  ext t
  simp only [Set.mem_setOf_eq]
  obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t
  have hTD := time_dictionary hL hR
  have hF2 := rightFacesPlane_eq hO n
  have hS := straddle_iff hO n t jL jR hL hR
  constructor
  · intro hnt
    by_cases hP : t ∈ pathTimes ξ n
    · rcases hP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨k, hk⟩)
      · exact absurd (betaR_gt hO n k t hk) (by omega)
    · right
      have : ¬ (jR ≤ n ∧ n < jL) := fun h => hP (hS.mp h)
      have hjL : jL ≤ n := by omega
      refine ⟨fun ⟨k, hk⟩ => by have := betaR_gt hO n k t hk; omega, jL, ?_, Or.inl hL⟩
      rw [hF2]
      exact ⟨hjL, hTD.2.2.1⟩
  · rintro (h | ⟨hb, j, hj, hj'⟩)
    · rcases h with rfl | ⟨k, hk⟩
      · exact le_rfl
      · exact (betaL_lt hO n k t hk).le
    · rw [hF2] at hj
      obtain ⟨hjn, -⟩ := hj
      by_contra hlt
      rcases hj' with h | h
      · rw [hL] at h
        have := Option.some.inj h
        subst this
        omega
      · rw [hR] at h
        have := Option.some.inj h
        subst this
        have hp := hS.mp ⟨hjn, by omega⟩
        rcases hp with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
        · omega
        · have := betaL_lt hO n k t hk; omega
        · exact hb ⟨k, hk⟩

end BipolarBusemann

end
