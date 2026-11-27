module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.FaceEx
public import BipolarBusemann.Internal.Boundary.StraddleStage
public import BipolarBusemann.Internal.Boundary.Consume
public import BipolarBusemann.Internal.Boundary.BetaRMain
public import BipolarBusemann.Internal.Boundary.BetaLFinal
public import BipolarBusemann.Frozen.Infinite.pathTimes

/-!
# Lemma 2.13, submap: the straddle lemma (packet IN6)

On `OscZ ξ`: for every `t` and `n`, `jR(t) ≤ n < jL(t)` iff `λ_t` is an edge of the path
`β_n^L ∪ {λ_n} ∪ β_n^R` (`straddle_iff`), and `β^L` has times `< n`, `β^R` times `> n`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

theorem ulTimes_spec {ξ : ℤ → Step} {a : ℤ} {N : ℕ} {t : ℤ} (h : t ∈ ulTimes ξ a N) :
    ∃ i : ℕ, i ≤ N ∧ lamId (shiftSeq ξ a) i ∈ (stage ξ a N).UL ∧ t = a + (i : ℤ) := by
  obtain ⟨e, he, hpt⟩ := h
  obtain ⟨i, hk, hit⟩ := exists_of_planeEdgeTime hpt
  obtain ⟨hi, hli⟩ := edgeTime_some _ hk
  exact ⟨i, hi, by rw [hli]; exact he, hit⟩

theorem urTimes_spec {ξ : ℤ → Step} {a : ℤ} {N : ℕ} {t : ℤ} (h : t ∈ urTimes ξ a N) :
    ∃ i : ℕ, N < i ∧ lamId (shiftSeq ξ a) i ∈ (stage ξ a N).UR ∧ t = a + (i : ℤ) := by
  obtain ⟨e, he, hev⟩ := h
  obtain ⟨k, hk⟩ := (eventually_of_evLim_eq_some hev).exists
  obtain ⟨i, hk', hit⟩ := exists_of_planeEdgeTime hk
  obtain ⟨hi, hli⟩ := edgeTime_some _ hk'
  refine ⟨i, ?_, by rw [hli]; exact he, hit⟩
  by_contra hle
  exact ur_not_lam_le (shiftSeq ξ a) N e he i (by omega) hli

/-- A left face of an upper-left edge is created after `n`. -/
theorem faceLeftOf_gt_of_ul {ξ : ℤ → Step} {n a₁ t j : ℤ} (ha₁ : a₁ ≤ n)
    (hUL : ∀ a' ≤ a₁, t ∈ ulTimes ξ a' (n - a').toNat) (h : faceLeftOf ξ t = some j) : n < j := by
  obtain ⟨a, ⟨hat, hk⟩, ha⟩ := ((faceSide_eventually h).and (eventually_le_atBot a₁)).exists
  obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop (n - a).toNat).and hk).exists
  obtain ⟨i, hiN, hiUL, hti⟩ := ulTimes_spec (hUL a ha)
  rw [faceT_eq] at hk2
  cases hfi : faceIdx (shiftSeq ξ a) k (sideDart ξ a t false) with
  | none => rw [hfi] at hk2; simp at hk2
  | some j' =>
    rw [hfi] at hk2
    have hjj : a + (j' : ℤ) = j := Option.some.inj hk2
    have hit : (t - a).toNat = i := by omega
    have hd : sideDart ξ a t false = 2 * lamId (shiftSeq ξ a) i := by
      unfold sideDart; rw [hit]; simp
    rw [hd] at hfi
    have hout : 2 * lamId (shiftSeq ξ a) i ∈ (stageN (shiftSeq ξ a) (n - a).toNat).outerCycle := by
      simp only [outerCycle, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨_, hiUL, rfl⟩))
    have := faceIdx_outer_gt (shiftSeq ξ a) hk1 hout hfi
    omega

/-- A right face of an upper-right edge is created by time `n`. -/
theorem faceRightOf_le_of_ur {ξ : ℤ → Step} {n a t : ℤ} (han : a ≤ n)
    (hUR : t ∈ urTimes ξ a (n - a).toNat) : ∃ j, faceRightOf ξ t = some j ∧ j ≤ n := by
  obtain ⟨i, hNi, hiUR, hti⟩ := urTimes_spec hUR
  set N := (n - a).toNat with hN
  obtain ⟨rl, hrl, hmem⟩ := urEdge_face (shiftSeq ξ a) N _ hiUR
  have hd : 2 * lamId (shiftSeq ξ a) i + 1 ∈ faceCycle rl :=
    mem_faceCycle.mpr (Or.inr ⟨_, hmem, rfl⟩)
  have hgood := good_stage ξ a N
  have hno := faceCycle_not_outer hgood hrl hd
  have hlt : lamId (shiftSeq ξ a) i < (stage ξ a N).E.length :=
    (inv_stage ξ a N).wf.lt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hiUR)))
  have hdlt : 2 * lamId (shiftSeq ξ a) i + 1 < 2 * (stage ξ a N).E.length := by omega
  obtain ⟨j, hjN, hj⟩ := faceT_isSome_of_nonouter ξ a N hdlt hno
  refine ⟨a + (j : ℤ), ?_, by omega⟩
  have := faceSide_of_stage ξ a N i true hlt (by simpa using hno)
  rw [hti]
  unfold faceRightOf
  rw [this]
  simpa using hj

theorem faceIdx_of_faceT {ξ : ℤ → Step} {a : ℤ} {k d : ℕ} {j : ℤ}
    (h : faceT ξ a k d = some j) : ∃ j' : ℕ, faceIdx (shiftSeq ξ a) k d = some j' ∧ a + (j' : ℤ) = j := by
  rw [faceT_eq] at h
  cases hfi : faceIdx (shiftSeq ξ a) k d with
  | none => rw [hfi] at h; simp at h
  | some j' => rw [hfi] at h; exact ⟨j', rfl, Option.some.inj h⟩

theorem sideDart_false (ξ : ℤ → Step) (a t : ℤ) :
    sideDart ξ a t false = 2 * lamId (shiftSeq ξ a) (t - a).toNat := by
  unfold sideDart; simp

theorem sideDart_true (ξ : ℤ → Step) (a t : ℤ) :
    sideDart ξ a t true = 2 * lamId (shiftSeq ξ a) (t - a).toNat + 1 := by
  unfold sideDart; simp

theorem straddle_iff {ξ : ℤ → Step} (hO : OscZ ξ) (n t jL jR : ℤ)
    (hL : faceLeftOf ξ t = some jL) (hR : faceRightOf ξ t = some jR) :
    (jR ≤ n ∧ n < jL) ↔ t ∈ pathTimes ξ n := by
  obtain ⟨hTD1, hTD2, -, -⟩ := time_dictionary hL hR
  have hL3 := bdy_L3 ξ hO n
  have hU3 := bdy_U3 ξ hO n
  unfold pathTimes
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hjR, hjL⟩
    obtain ⟨a, ⟨⟨hat, hkL⟩, ⟨-, hkR⟩⟩, han⟩ := (((faceSide_eventually hL).and
      (faceSide_eventually hR)).and (eventually_le_atBot n)).exists
    obtain ⟨k, hk1, hk2L, hk2R⟩ := ((eventually_ge_atTop (n - a).toNat).and (hkL.and hkR)).exists
    set N := (n - a).toNat with hN
    set i := (t - a).toNat with hi
    have hti : t = a + (i : ℤ) := by omega
    obtain ⟨jl', hjl', hjl⟩ := faceIdx_of_faceT hk2L
    obtain ⟨jr', hjr', hjr⟩ := faceIdx_of_faceT hk2R
    rw [sideDart_false] at hjl'
    rw [sideDart_true] at hjr'
    have hout := outer_of_faces (shiftSeq ξ a) hk1 hjr' (by omega) hjl' (by omega)
    rcases hout with hUL | hUR
    · obtain ⟨i', hi'N, hi'e⟩ := ul_is_lam (shiftSeq ξ a) N _ hUL
      have hii : i' = i := lamId_inj _ hi'e
      subst hii
      have hmem : t ∈ ulTimes ξ a N := by
        refine ⟨lamId (shiftSeq ξ a) i, hUL, ?_⟩
        rw [planeEdgeTime_of_some (edgeTime_lamId _ hi'N), hti]
      have : t ∈ {t | ∃ a ≤ n, t ∈ ulTimes ξ a (n - a).toNat} := ⟨a, han, hmem⟩
      rw [hL3] at this
      simp only [Set.mem_setOf_eq] at this
      tauto
    · obtain ⟨t', hev⟩ := bdy_E1 ξ hO n a han _ hUR
      have hmem : t ∈ urTimes ξ a N := by
        refine ⟨lamId (shiftSeq ξ a) i, hUR, ?_⟩
        obtain ⟨k', hk'⟩ := (eventually_of_evLim_eq_some hev).exists
        obtain ⟨i2, hk2, hit2⟩ := exists_of_planeEdgeTime hk'
        obtain ⟨-, hli2⟩ := edgeTime_some _ hk2
        have := lamId_inj _ hli2
        rw [hti]
        rw [hev, hit2, this]
      have : t ∈ {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} := ⟨a, han, hmem⟩
      rw [hU3] at this
      simp only [Set.mem_setOf_eq] at this
      tauto
  · intro hp
    have hB : t = n ∨ (∃ k : ℕ+, betaL ξ n k = some t) ∨ (∃ k : ℕ+, betaR ξ n k = some t) := hp
    rcases hB with rfl | hBL | hBR
    · exact ⟨hTD1, hTD2⟩
    · have : t ∈ {t | t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t} := Or.inr hBL
      rw [← hL3] at this
      obtain ⟨a, han, hmem⟩ := this
      obtain ⟨i, hiN, -, hti⟩ := ulTimes_spec hmem
      have hN : a + ((n - a).toNat : ℤ) = n := by omega
      refine ⟨by omega, faceLeftOf_gt_of_ul han (fun a' ha' => ?_) hL⟩
      exact bdy_L1 ξ n a a' ha' han hmem
    · have : t ∈ {t | ∃ k : ℕ+, betaR ξ n k = some t} := hBR
      rw [← hU3] at this
      obtain ⟨a, han, hmem⟩ := this
      obtain ⟨j, hj, hjn⟩ := faceRightOf_le_of_ur han hmem
      obtain ⟨i, hNi, -, hti⟩ := urTimes_spec hmem
      have hN : a + ((n - a).toNat : ℤ) = n := by omega
      rw [hR] at hj
      have := Option.some.inj hj
      refine ⟨by omega, by omega⟩

end BipolarBusemann

end
