module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.RightOut
public import BipolarBusemann.Internal.Boundary.MergeUR
public import BipolarBusemann.Internal.Boundary.MergeSeq

/-!
# Lemma 2.15, right case: MG-a and merging of the paths from two heads (packet IN7)

For `i ≤ j`, the time sets `{β^R_i(k)}` and `{β^R_j(k)}` of the rightmost paths from the heads of
`λ_i`, `λ_j` have finite symmetric difference (`rightTimes_finite_diff`); hence the two paths have a
common tail up to a shift (`rightPathPlane_merge_true`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The time set of the rightmost path from the head of `λ_j`. -/
def rightTimes (ξ : ℤ → Step) (j : ℤ) : Set ℤ := {t | ∃ n : ℕ, rightPathPlane ξ n (j, true) = some t}

/-- The total face yield of the steps `i + 1, …, j`. -/
def yieldSum (ξ : ℤ → Step) (i j : ℤ) : ℕ :=
  ∑ k ∈ Finset.range (j - i).toNat, stepY (ξ (i + 1 + k))

theorem bdy_U3' {ξ : ℤ → Step} (hO : OscZ ξ) (n : ℤ) :
    {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} = rightTimes ξ n := by
  rw [bdy_U3 ξ hO n]
  ext t
  simp only [Set.mem_setOf_eq, rightTimes]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨(k : ℕ) - 1, hk⟩
  · rintro ⟨m, hm⟩; exact ⟨⟨m + 1, by omega⟩, by simpa [betaR] using hm⟩

theorem evLim_planeEdgeTime_lamId (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    evLim (fun k' => planeEdgeTime ξ a k' (lamId (shiftSeq ξ a) k)) = some (a + (k : ℤ)) := by
  apply evLim_of_eventually
  rw [eventually_atTop]
  exact ⟨k, fun k' hk' => planeEdgeTime_of_some (edgeTime_lamId _ hk')⟩

theorem stage_eq_stageN (ξ : ℤ → Step) (a : ℤ) (N : ℕ) :
    stage ξ a N = stageN (shiftSeq ξ a) N := rfl

/-- `rightTimes i ⊆ rightTimes j ∪ (i, j]`. -/
theorem rightTimes_sub {ξ : ℤ → Step} (hO : OscZ ξ) {i j : ℤ} (hij : i ≤ j) {t : ℤ}
    (ht : t ∈ rightTimes ξ i) : t ∈ rightTimes ξ j ∨ (i < t ∧ t ≤ j) := by
  rw [← bdy_U3' hO i] at ht
  obtain ⟨a, han, e, he, hev⟩ := ht
  obtain ⟨p, hp⟩ := List.getElem?_of_mem he
  set N := (i - a).toNat with hN
  set m := (j - i).toNat with hm
  have hNm : N + m = (j - a).toNat := by omega
  rcases ur_track (shiftSeq ξ a) N p e hp m with ⟨k, hk1, hk2, hk3⟩ | ⟨q, -, hq⟩
  · right
    have h1 := evLim_planeEdgeTime_lamId ξ a k
    rw [hk3] at h1
    rw [hev] at h1
    have : t = a + (k : ℤ) := Option.some.inj h1
    omega
  · left
    rw [← bdy_U3' hO j]
    refine ⟨a, by omega, e, ?_, hev⟩
    rw [stage_eq_stageN, ← hNm]
    exact List.mem_of_getElem? hq

/-- `rightTimes j ⊆ rightTimes i ∪ {β_j(r+1) : r < W}`. -/
theorem rightTimes_sub' {ξ : ℤ → Step} (hO : OscZ ξ) {i j : ℤ} (hij : i ≤ j) {t : ℤ}
    (ht : t ∈ rightTimes ξ j) :
    t ∈ rightTimes ξ i ∨ ∃ r < yieldSum ξ i j, rightPathPlane ξ r (j, true) = some t := by
  rw [← bdy_U3' hO j] at ht
  obtain ⟨a₁, han₁, hmem₁⟩ := ht
  have hmem := bdy_U1 ξ j a₁ (min a₁ i) (min_le_left _ _) han₁ hmem₁
  have hai : min a₁ i ≤ i := min_le_right _ _
  have hai' : min a₁ i ≤ j := le_trans hai hij
  generalize min a₁ i = a at hmem hai hai'
  obtain ⟨e, he, hev⟩ := hmem
  set N := (i - a).toNat with hN
  set m := (j - i).toNat with hm
  have hNm : N + m = (j - a).toNat := by omega
  obtain ⟨X, D, hUR, hD, hX⟩ := ur_split (shiftSeq ξ a) N m
  have heUR : e ∈ X ++ D := by
    rw [← hUR, hNm]; exact he
  rcases List.mem_append.mp heUR with hX' | hD'
  · right
    obtain ⟨r, hr⟩ := List.getElem?_of_mem hX'
    have hrl : r < X.length := (List.getElem?_eq_some_iff.mp hr).1
    have hsum : ∑ k ∈ Finset.range m, stepY (shiftSeq ξ a (N + k)) = yieldSum ξ i j := by
      unfold yieldSum
      apply Finset.sum_congr (by congr 1)
      intro k _
      unfold shiftSeq
      congr 2
      omega
    refine ⟨r, by omega, ?_⟩
    have hget : (stage ξ a (j - a).toNat).UR[r]? = some e := by
      rw [stage_eq_stageN, ← hNm, hUR, List.getElem?_append_left hrl, hr]
    have hu : urT ξ j a r = some t := by simp [urT, hget, hev]
    obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO j r
    have h3 : ∀ᶠ a' in atBot, urT ξ j a' r = some t :=
      eventually_atBot.mpr ⟨a, fun a' ha' => urT_prefix ξ j ha' hai' hu⟩
    have := urT_unique ξ j h2 h3
    rw [← this]; exact h1
  · left
    rw [← bdy_U3' hO i]
    refine ⟨a, hai, e, ?_, hev⟩
    exact hD.subset hD'

/-- MG-a: the time sets of the paths from `λ_i^+` and `λ_j^+` agree above some level. -/
theorem rightTimes_finite_diff {ξ : ℤ → Step} (hO : OscZ ξ) {i j : ℤ} (hij : i ≤ j) :
    ∃ M : ℤ, ∀ x : ℤ, M < x → (x ∈ rightTimes ξ i ↔ x ∈ rightTimes ξ j) := by
  classical
  set S : Finset ℤ := (Finset.range (yieldSum ξ i j)).image
    (fun r => (rightPathPlane ξ r (j, true)).getD 0) with hS
  obtain ⟨M0, hM0⟩ := S.bddAbove
  refine ⟨max M0 j, fun x hx => ⟨fun hxi => ?_, fun hxj => ?_⟩⟩
  · rcases rightTimes_sub hO hij hxi with h | h
    · exact h
    · exfalso; have := le_max_right M0 j; omega
  · rcases rightTimes_sub' hO hij hxj with h | ⟨r, hr, hrx⟩
    · exact h
    · exfalso
      have hmem : x ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, by rw [hrx]; rfl⟩
      have := hM0 hmem
      have := le_max_left M0 j
      omega

/-- The `k`-th time of the rightmost path from the head of `λ_j`. -/
noncomputable def rightSeq (ξ : ℤ → Step) (j : ℤ) (k : ℕ) : ℤ :=
  (rightPathPlane ξ k (j, true)).getD 0

theorem rightPathPlane_eq_rightSeq {ξ : ℤ → Step} (hO : OscZ ξ) (j : ℤ) (k : ℕ) :
    rightPathPlane ξ k (j, true) = some (rightSeq ξ j k) := by
  obtain ⟨t, h⟩ := rightPathPlane_true_some hO k j
  simp [rightSeq, h]

theorem rightSeq_strictMono {ξ : ℤ → Step} (hO : OscZ ξ) (j : ℤ) : StrictMono (rightSeq ξ j) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h1 := rightPathPlane_eq_rightSeq hO j k
  obtain ⟨t', h2, h3⟩ := rightOutPlane_true_some hO (rightSeq ξ j k)
  have h4 := rightPathPlane_eq_rightSeq hO j (k + 1)
  rw [rightPathPlane_succ', h1] at h4
  simp only [Option.bind_some] at h4
  rw [h2] at h4
  have := Option.some.inj h4
  omega

theorem mem_range_rightSeq {ξ : ℤ → Step} (hO : OscZ ξ) (j x : ℤ) :
    x ∈ Set.range (rightSeq ξ j) ↔ x ∈ rightTimes ξ j := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rightPathPlane_eq_rightSeq hO j k⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := rightPathPlane_eq_rightSeq hO j n
    rw [hn] at this
    exact (Option.some.inj this).symm

theorem rightPathPlane_merge_le {ξ : ℤ → Step} (hO : OscZ ξ) {i j : ℤ} (hij : i ≤ j) :
    ∃ s t : ℕ, ∀ n : ℕ, rightPathPlane ξ (s + n) (i, true) = rightPathPlane ξ (t + n) (j, true) := by
  obtain ⟨M, hM⟩ := rightTimes_finite_diff hO hij
  obtain ⟨s, t, hst⟩ := merge_of_tail (rightSeq ξ i) (rightSeq ξ j) (rightSeq_strictMono hO i)
    (rightSeq_strictMono hO j) M (fun x hx => by
      rw [mem_range_rightSeq hO, mem_range_rightSeq hO]; exact hM x hx)
  exact ⟨s, t, fun n => by
    rw [rightPathPlane_eq_rightSeq hO, rightPathPlane_eq_rightSeq hO, hst n]⟩

/-- Merging of the rightmost paths from two heads. -/
theorem rightPathPlane_merge_true {ξ : ℤ → Step} (hO : OscZ ξ) (i j : ℤ) :
    ∃ s t : ℕ, ∀ n : ℕ, rightPathPlane ξ (s + n) (i, true) = rightPathPlane ξ (t + n) (j, true) := by
  rcases le_total i j with h | h
  · exact rightPathPlane_merge_le hO h
  · obtain ⟨s, t, hst⟩ := rightPathPlane_merge_le hO h
    exact ⟨t, s, fun n => (hst n).symm⟩

end BipolarBusemann

end
