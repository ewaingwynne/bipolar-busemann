module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SubmapStep
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.RightFacesPlane
public import BipolarBusemann.Frozen.Infinite.FaceAdjPlane
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain

/-!
# Lemma 2.13, submap: (F1) and (F2) (packet IN6)

`LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ east}` and
`RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ east}`, on `OscZ ξ`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Side preservation: off the path both faces of an edge are on the same side of `n`. -/
theorem side_preservation {ξ : ℤ → Step} (hO : OscZ ξ) (n t jL jR : ℤ)
    (hL : faceLeftOf ξ t = some jL) (hR : faceRightOf ξ t = some jR) (hnp : t ∉ pathTimes ξ n) :
    (n < jR ∧ n < jL) ∨ (jR ≤ n ∧ jL ≤ n) := by
  have h := straddle_iff hO n t jL jR hL hR
  have hTD := time_dictionary hL hR
  have : ¬ (jR ≤ n ∧ n < jL) := fun hh => hnp (h.mp hh)
  omega

theorem faces_of_exh {ξ : ℤ → Step} (hO : OscZ ξ) (t : ℤ) :
    ∃ jL jR, faceLeftOf ξ t = some jL ∧ faceRightOf ξ t = some jR := by
  have hV := vertexExh_of_oscZ hO
  obtain ⟨a, ha⟩ := faceLeftOf_exists hV t
  obtain ⟨b, hb⟩ := faceRightOf_exists hV t
  exact ⟨a, b, ha, hb⟩

/-- (F1). -/
theorem leftFacesPlane_eq {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ Step.east} := by
  ext j
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, htP, j₀, hj₀, hrt⟩
    obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t
    rw [hL] at hj₀
    have hj₀' := Option.some.inj hj₀
    subst hj₀'
    have h0 := (straddle_iff hO n t _ jR hL hR).mpr htP
    have hTD := time_dictionary hL hR
    induction hrt with
    | refl => exact ⟨h0.2, hTD.2.2.1⟩
    | tail _ hstep ih =>
      rename_i x y
      obtain ⟨ihn, -⟩ := ih
      rcases hstep with ⟨t', ht'P, hx, hy⟩ | ⟨t', ht'P, hy, hx⟩
      · obtain ⟨a, b, ha, hb⟩ := faces_of_exh hO t'
        rw [ha] at hx; rw [hb] at hy
        have hx' := Option.some.inj hx
        have hy' := Option.some.inj hy
        have := side_preservation hO n t' a b ha hb ht'P
        refine ⟨by omega, ?_⟩
        rw [← hy']; exact (time_dictionary ha hb).2.2.2
      · obtain ⟨a, b, ha, hb⟩ := faces_of_exh hO t'
        rw [ha] at hy; rw [hb] at hx
        have hx' := Option.some.inj hx
        have hy' := Option.some.inj hy
        have := side_preservation hO n t' a b ha hb ht'P
        refine ⟨by omega, ?_⟩
        rw [← hy']; exact (time_dictionary ha hb).2.2.1
  · rintro ⟨hn, hne⟩
    suffices H : ∀ m : ℕ, ∀ j : ℤ, (j - n).toNat = m → n < j → ξ j ≠ Step.east →
        j ∈ LeftFacesPlane ξ (pathTimes ξ n) from H _ j rfl hn hne
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hm hn hne
      have hC := faceLeftOf_pred hne
      by_cases hP : (j - 1) ∈ pathTimes ξ n
      · exact ⟨j - 1, hP, j, hC, Relation.ReflTransGen.refl⟩
      · obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO (j - 1)
        rw [hC] at hL
        have hjj := Option.some.inj hL
        subst hjj
        have hs := side_preservation hO n (j - 1) j jR hC hR hP
        have hTD := time_dictionary hC hR
        have hn' : n < jR := by omega
        have := ih (jR - n).toNat (by omega) jR rfl hn' hTD.2.2.2
        obtain ⟨t, htP, j₀, hj₀, hrt⟩ := this
        exact ⟨t, htP, j₀, hj₀, hrt.tail (Or.inr ⟨j - 1, hP, hC, hR⟩)⟩

/-- (F2). -/
theorem rightFacesPlane_eq {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ Step.east} := by
  ext j
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, htP, j₀, hj₀, hrt⟩
    obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t
    rw [hR] at hj₀
    have hj₀' := Option.some.inj hj₀
    subst hj₀'
    have h0 := (straddle_iff hO n t jL _ hL hR).mpr htP
    have hTD := time_dictionary hL hR
    induction hrt with
    | refl => exact ⟨h0.1, hTD.2.2.2⟩
    | tail _ hstep ih =>
      rename_i x y
      obtain ⟨ihn, -⟩ := ih
      rcases hstep with ⟨t', ht'P, hx, hy⟩ | ⟨t', ht'P, hy, hx⟩
      · obtain ⟨a, b, ha, hb⟩ := faces_of_exh hO t'
        rw [ha] at hx; rw [hb] at hy
        have hx' := Option.some.inj hx
        have hy' := Option.some.inj hy
        have := side_preservation hO n t' a b ha hb ht'P
        refine ⟨by omega, ?_⟩
        rw [← hy']; exact (time_dictionary ha hb).2.2.2
      · obtain ⟨a, b, ha, hb⟩ := faces_of_exh hO t'
        rw [ha] at hy; rw [hb] at hx
        have hx' := Option.some.inj hx
        have hy' := Option.some.inj hy
        have := side_preservation hO n t' a b ha hb ht'P
        refine ⟨by omega, ?_⟩
        rw [← hy']; exact (time_dictionary ha hb).2.2.1
  · rintro ⟨hn, hne⟩
    suffices H : ∀ m : ℕ, ∀ j : ℤ, (n - j).toNat = m → j ≤ n → ξ j ≠ Step.east →
        j ∈ RightFacesPlane ξ (pathTimes ξ n) from H _ j rfl hn hne
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hm hn hne
      have hC := faceRightOf_self hne
      by_cases hP : j ∈ pathTimes ξ n
      · exact ⟨j, hP, j, hC, Relation.ReflTransGen.refl⟩
      · obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO j
        rw [hC] at hR
        have hjj := Option.some.inj hR
        subst hjj
        have hs := side_preservation hO n j jL j hL hC hP
        have hTD := time_dictionary hL hC
        have hn' : jL ≤ n := by omega
        have := ih (n - jL).toNat (by omega) jL rfl hn' hTD.2.2.1
        obtain ⟨t, htP, j₀, hj₀, hrt⟩ := this
        exact ⟨t, htP, j₀, hj₀, hrt.tail (Or.inl ⟨j, hP, hL, hC⟩)⟩

end BipolarBusemann

end
