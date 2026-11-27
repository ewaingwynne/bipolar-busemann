/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ExhaustRun
public import BipolarBusemann.Internal.KMSW.Main

/-!
# Deterministic exhaustion: the endpoint of `λ_t` is interior at a later stage (packet LL-B3b)

`vertexExh_of_times` is the exact deterministic statement used for `VertexExh`.  With
`L = (Zwalk ξ ·).1`, `R = (Zwalk ξ ·).2` and times `a₀ < t < i < j` such that

* (H1) `R a₀ < R u` for `a₀ < u ≤ t` (a strict past minimum of `R`; this makes the upper-right boundary
  non-empty at all times `a₀ < u ≤ t` and the first step a face step),
* (H2) some `s` with `a₀ ≤ s < t` has `L s < L t` (only needed for the tail endpoint),
* (H3) `R i ≤ R u` for `a₀ ≤ u ≤ i` (a weak running minimum of `R`: the upper-right boundary is empty),
* (H4) `L j < L u` for `a₀ ≤ u < j` (a strict running minimum of `L`: the upper-left boundary is the new
  active edge, whose tail is a new vertex),

both endpoints of `λ_t` are off the outer cycle of the stage `m_{a₀, j}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Exhaust

open KState

theorem Zwalk_step (ξ : ℤ → Step) (n : ℤ) : Zwalk ξ n = Zwalk ξ (n - 1) + (ξ n).vec := by
  have h := Zwalk_sub ξ (show n - 1 ≤ n by omega)
  have h2 : incr ξ (n - 1) n = (ξ n).vec := by
    unfold incr
    have : Finset.Ioc (n - 1) n = {n} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [this]
  rw [h2] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.1 h

theorem L_step (ξ : ℤ → Step) (n : ℤ) : (Zwalk ξ n).1 = (Zwalk ξ (n - 1)).1 + (ξ n).vec.1 := by
  have := congrArg Prod.fst (Zwalk_step ξ n); simpa using this

theorem R_step (ξ : ℤ → Step) (n : ℤ) : (Zwalk ξ n).2 = (Zwalk ξ (n - 1)).2 + (ξ n).vec.2 := by
  have := congrArg Prod.snd (Zwalk_step ξ n); simpa using this

theorem shiftSeq_eq (ξ : ℤ → Step) (a : ℤ) (n : ℕ) : shiftSeq ξ a n = ξ (a + n + 1) := rfl

theorem inf'_eq_of_min {g : ℤ → ℤ} {a b c : ℤ} (hab : a ≤ b) (hc : c ∈ Finset.Icc a b)
    (h : ∀ u ∈ Finset.Icc a b, g c ≤ g u) :
    (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) g = g c :=
  le_antisymm (Finset.inf'_le _ hc) (Finset.le_inf' _ _ h)

/-- The upper-right boundary is non-empty if `R a` is the minimum and `R (a + k) > R a`. -/
theorem UR_ne_nil (ξ : ℤ → Step) (a : ℤ) (k : ℕ)
    (hmin : ∀ u, a ≤ u → u ≤ a + k → (Zwalk ξ a).2 ≤ (Zwalk ξ u).2)
    (hgt : (Zwalk ξ a).2 < (Zwalk ξ (a + k)).2) : (stage ξ a k).UR ≠ [] := by
  intro hnil
  have h := (lemma_2_7_lengths ξ a k).2.2.2
  have hinf := inf'_eq_of_min (g := fun j => (Zwalk ξ j).2) (a := a) (b := a + k) (c := a)
    (by omega) (by simp) (fun u hu => hmin u (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2)
  rw [hnil] at h
  simp only [List.length_nil, Nat.cast_zero] at h
  rw [hinf] at h
  omega

/-- The upper-right boundary is empty at a weak running minimum of `R`. -/
theorem UR_eq_nil (ξ : ℤ → Step) (a : ℤ) (k : ℕ)
    (hmin : ∀ u, a ≤ u → u ≤ a + k → (Zwalk ξ (a + k)).2 ≤ (Zwalk ξ u).2) :
    (stage ξ a k).UR = [] := by
  have h := (lemma_2_7_lengths ξ a k).2.2.2
  have hinf := inf'_eq_of_min (g := fun j => (Zwalk ξ j).2) (a := a) (b := a + k) (c := a + k)
    (by omega) (by simp) (fun u hu => hmin u (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2)
  rw [hinf] at h
  have h0 : (stage ξ a k).UR.length = 0 := by omega
  exact List.length_eq_zero_iff.1 h0


theorem UL_len (ξ : ℤ → Step) (a : ℤ) (k : ℕ) {b : ℤ} (hb : a + k = b) (hab : a ≤ b) :
    ((stage ξ a k).UL.length : ℤ) = (Zwalk ξ b).1 -
      (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) (fun j => (Zwalk ξ j).1) + 1 := by
  subst hb
  exact (lemma_2_7_lengths ξ a k).2.2.1

/-- A step at which `L` strictly decreases is a face step `(x, y)` with `L` decreasing by `x`. -/
theorem step_face_of_L_lt (ξ : ℤ → Step) {n : ℤ} (h : (Zwalk ξ n).1 < (Zwalk ξ (n - 1)).1) :
    ∃ x y : ℕ, ξ n = Step.face x y ∧ (Zwalk ξ n).1 = (Zwalk ξ (n - 1)).1 - x := by
  have h1 := L_step ξ n
  cases hξ : ξ n with
  | east => rw [hξ] at h1; simp [Step.vec] at h1; omega
  | face x y => exact ⟨x, y, rfl, by rw [hξ] at h1; simpa [Step.vec, sub_eq_add_neg] using h1⟩

/-- At a strict running minimum of `L`, the upper-left boundary after the last step has only edges
with tails `≥ nv` of the previous stage. -/
theorem UL_new_at_strict_min (ξ : ℤ → Step) {a j : ℤ} (haj : a < j)
    (H4 : ∀ u, a ≤ u → u < j → (Zwalk ξ j).1 < (Zwalk ξ u).1) {J' : ℕ} (hJ' : (j - a).toNat = J' + 1) :
    ∀ e ∈ (stageN (shiftSeq ξ a) (J' + 1)).UL,
      (stageN (shiftSeq ξ a) J').nv ≤ ((stageN (shiftSeq ξ a) (J' + 1)).edge e).tail := by
  have hj : a + (J' : ℤ) + 1 = j := by omega
  obtain ⟨x, y, hxy, hLx⟩ := step_face_of_L_lt ξ (n := j) (H4 (j - 1) (by omega) (by omega))
  have hz : shiftSeq ξ a J' = Step.face x y := by rw [shiftSeq_eq, hj, hxy]
  have haJ : a + (J' : ℤ) = j - 1 := by omega
  have hlen := UL_len ξ a J' haJ (by omega)
  have hs := (good_stageN (shiftSeq ξ a) J').inv
  obtain ⟨u, hu, hue⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr (show a ≤ j - 1 by omega))
    (fun u => (Zwalk ξ u).1)
  have hu' := Finset.mem_Icc.1 hu
  have hlt := H4 u hu'.1 (by omega)
  have hfm : 0 < fm (stageN (shiftSeq ξ a) J') x := by
    unfold fm faceM
    rw [hue] at hlen
    have hk : 0 < (stageN (shiftSeq ξ a) J').UL.length := List.length_pos_iff.mpr hs.wf.ne
    change 0 < x - min ((stageN (shiftSeq ξ a) J').UL.length - 1) x
    change ((stageN (shiftSeq ξ a) J').UL.length : ℤ) = _ at hlen
    omega
  rw [stageN_succ, hz]
  exact face_UL_new hs x y hfm


/-- **Deterministic exhaustion.**  Under (H1)-(H4) below, both endpoints of `λ_t` are off the outer cycle
of the stage `m_{a₀, j}`. -/
theorem vertexExh_of_times (ξ : ℤ → Step) {t a₀ i j : ℤ} (σ : Bool)
    (ha : a₀ < t) (hti : t < i) (hij : i < j)
    (H1 : ∀ u, a₀ < u → u ≤ t → (Zwalk ξ a₀).2 < (Zwalk ξ u).2)
    (H2 : ∃ s, a₀ ≤ s ∧ s < t ∧ (Zwalk ξ s).1 < (Zwalk ξ t).1)
    (H3 : ∀ u, a₀ ≤ u → u ≤ i → (Zwalk ξ i).2 ≤ (Zwalk ξ u).2)
    (H4 : ∀ u, a₀ ≤ u → u < j → (Zwalk ξ j).1 < (Zwalk ξ u).1) :
    IntV (stage ξ a₀ (j - a₀).toNat) (endId (shiftSeq ξ a₀) (t - a₀).toNat σ) := by
  obtain ⟨J', hJ'⟩ : ∃ J', (j - a₀).toNat = J' + 1 := ⟨(j - a₀).toNat - 1, by omega⟩
  have hTt : a₀ + (((t - a₀).toNat : ℕ) : ℤ) = t := by omega
  have hIi : a₀ + (((i - a₀).toNat : ℕ) : ℤ) = i := by omega
  set T := (t - a₀).toNat with hT
  set I := (i - a₀).toNat with hI
  have hTI : T ≤ I := by omega
  have hIJ : I ≤ J' := by omega
  have hURT : (stageN (shiftSeq ξ a₀) T).UR ≠ [] := by
    refine UR_ne_nil ξ a₀ T (fun u h1 h2 => ?_) (by rw [hTt]; exact H1 t ha le_rfl)
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact (H1 u h (by omega)).le
  have hURI : (stageN (shiftSeq ξ a₀) I).UR = [] := by
    refine UR_eq_nil ξ a₀ I (fun u h1 h2 => ?_)
    rw [hIi]
    exact H3 u h1 (by omega)
  have hULJ := UL_new_at_strict_min ξ (a := a₀) (j := j) (by omega) H4 hJ'
  have hgoal : ∀ s, s ≤ T → (stageN (shiftSeq ξ a₀) s).UR ≠ [] →
      IntV (stageN (shiftSeq ξ a₀) (J' + 1)) (endId (shiftSeq ξ a₀) s true) := by
    intro s hsT hURs
    refine intV_head_lam (shiftSeq ξ a₀) (s := s) (I := I) (J := J' + 1) (by omega) (by omega)
      hURs hURI (fun e he => ?_)
    exact (stageN_nv_mono (shiftSeq ξ a₀) (by omega : s ≤ J')).trans (hULJ e he)
  change IntV (stageN (shiftSeq ξ a₀) (j - a₀).toNat) _
  rw [hJ']
  cases σ with
  | true => exact hgoal T le_rfl hURT
  | false =>
    obtain ⟨s0, hs0a, hs0t, hs0L⟩ := H2
    have hface0 : ∃ x y, shiftSeq ξ a₀ 0 = Step.face x y := by
      rw [shiftSeq_eq]
      cases hξ : ξ (a₀ + ((0 : ℕ) : ℤ) + 1) with
      | face x y => exact ⟨x, y, rfl⟩
      | east =>
        exfalso
        have h1 := R_step ξ (a₀ + ((0 : ℕ) : ℤ) + 1)
        have h2 := H1 (a₀ + 1) (by omega) (by omega)
        simp only [Nat.cast_zero, add_zero] at hξ h1
        rw [hξ] at h1
        simp [Step.vec] at h1
        omega
    have hL : ∀ x y, shiftSeq ξ a₀ (T - 1) = Step.face x y →
        x + 2 ≤ (stageN (shiftSeq ξ a₀) (T - 1)).UL.length := by
      intro x y hxy
      rw [shiftSeq_eq] at hxy
      have hat : a₀ + ((T - 1 : ℕ) : ℤ) + 1 = t := by omega
      rw [hat] at hxy
      have h1 := L_step ξ t
      rw [hxy] at h1
      simp only [Step.vec] at h1
      have hlen := UL_len ξ a₀ (T - 1) (b := t - 1) (by omega) (by omega)
      have hinf := Finset.inf'_le (fun j => (Zwalk ξ j).1) (s := Finset.Icc a₀ (t - 1)) (b := s0)
        (Finset.mem_Icc.2 ⟨hs0a, by omega⟩)
      change ((stageN (shiftSeq ξ a₀) (T - 1)).UL.length : ℤ) = _ at hlen
      omega
    obtain ⟨s, hs1, hsT, hv⟩ := tail_eq_head_lam (shiftSeq ξ a₀) (T := T) (by omega) hURT hface0 hL
    rw [hv]
    refine hgoal s hsT.le ?_
    refine UR_ne_nil ξ a₀ s (fun u h1 h2 => ?_) (H1 (a₀ + s) (by omega) (by omega))
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact (H1 u h (by omega)).le

end Internal.LocalLimit.Exhaust

end BipolarBusemann

end
