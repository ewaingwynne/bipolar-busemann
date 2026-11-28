module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Beta

/-!
# Lemma 4.13 (packet B3F): colouring the edges by their creation time

`Cr ζ t e`: the edge id `e` is created by the step leading to stage `t` (or is `λ_0`, `t = 0`).  `T1 ζ t`,
`T2 ζ t`: the time `t` lies in an `S_1`-block `[N^R_k, N^L_k)`, resp. an `S_2`-block `[N^L_k, N^R_{k+1})`.
`S1c ζ e`: the edge `e` is created at an `S_1` time.

`col_run` is the generic colour propagation along a run of steps.  `blockH_all` (with `s1_part`,
`s2_part`): during an `S_1`-block the block `Z` of the upper-left list and the whole upper-right list consist
of `S_1`-created edges and the prefix `P` of the upper-left list contains none; during an `S_2`-block the
upper-left list contains no `S_1`-created edge.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The edge id `e` is created by the step leading to stage `t` (`e = λ_0` for `t = 0`). -/
def Cr (ζ : ℕ → Step) (t e : ℕ) : Prop :=
  e < (stageN ζ t).E.length ∧ (t = 0 ∨ (stageN ζ (t - 1)).E.length ≤ e)

/-- `t` is an `S_1` time: `N^R_k ≤ t < N^L_k` for some `k`. -/
def T1 (ζ : ℕ → Step) (t : ℕ) : Prop := ∃ k, NRk ζ k ≤ t ∧ t < NLk ζ k

/-- `t` is an `S_2` time: `N^L_k ≤ t < N^R_{k+1}` for some `k`. -/
def T2 (ζ : ℕ → Step) (t : ℕ) : Prop := ∃ k, NLk ζ k ≤ t ∧ t < NRk ζ (k + 1)

/-- The edge id `e` is created at an `S_1` time. -/
def S1c (ζ : ℕ → Step) (e : ℕ) : Prop := ∃ t, T1 ζ t ∧ Cr ζ t e

theorem cr_unique {ζ : ℕ → Step} {t t' e : ℕ} (h : Cr ζ t e) (h' : Cr ζ t' e) : t = t' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases h'.2 with h0 | h0
    · omega
    · have := stage_E_length_mono ζ (show t ≤ t' - 1 by omega)
      have := h.1
      omega
  · rcases h.2 with h0 | h0
    · omega
    · have := stage_E_length_mono ζ (show t' ≤ t - 1 by omega)
      have := h'.1
      omega

theorem cr_succ {ζ : ℕ → Step} {t e : ℕ} (h1 : (stageN ζ t).E.length ≤ e)
    (h2 : e < (stageN ζ (t + 1)).E.length) : Cr ζ (t + 1) e :=
  ⟨h2, Or.inr (by simpa using h1)⟩

theorem NLk_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : StrictMono (NLk ζ) :=
  strictMono_nat_of_lt_succ fun k => (NLk_lt_NRk hL hR k).trans (NRk_lt_NLk hL (k + 1))

theorem T1_not_T2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t : ℕ} (h1 : T1 ζ t) (h2 : T2 ζ t) : False := by
  obtain ⟨k, a1, a2⟩ := h1
  obtain ⟨k', b1, b2⟩ := h2
  rcases Nat.lt_or_ge k' k with h | h
  · have := (NRk_strictMono hL hR).monotone (show k' + 1 ≤ k by omega)
    omega
  · have := (NLk_strictMono hL hR).monotone h
    omega

theorem T1_or_T2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (t : ℕ) : T1 ζ t ∨ T2 ζ t := by
  obtain ⟨i, ⟨h1, h2⟩, -⟩ := partition_times hL hR t
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [tmSeq_even, tmSeq_odd] at *
    exact Or.inl ⟨k, h1, h2⟩
  · rw [tmSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tmSeq_even] at *
    exact Or.inr ⟨k, h1, h2⟩

theorem not_S1c {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t e : ℕ} (hc : Cr ζ t e) (h2 : T2 ζ t) : ¬ S1c ζ e := by
  rintro ⟨t', h1, hc'⟩
  rw [cr_unique hc' hc] at h1
  exact T1_not_T2 hL hR h1 h2

/-- **Colour propagation.**  Let `B` stay a suffix of the upper-right list during the stages `i, …, i + d`.
If the part of `UR i` above `B`, the part of `UL i` beyond position `p`, and all edges created at the times
`i + 1, …, i + d` satisfy `Q`, then so do the part of `UL (i + d)` beyond `p` and the part of `UR (i + d)`
above `B`. -/
theorem col_run (ζ : ℕ → Step) (i p : ℕ) (Q : ℕ → Prop) (B : List ℕ) :
    ∀ d, (∀ m, i ≤ m → m ≤ i + d → B <:+ (stageN ζ m).UR) →
      (∀ Y, (stageN ζ i).UR = Y ++ B → ∀ e ∈ Y, Q e) →
      (∀ e ∈ (stageN ζ i).UL.drop p, Q e) →
      (∀ t, i < t → t ≤ i + d → ∀ e, Cr ζ t e → Q e) →
      (∀ e ∈ (stageN ζ (i + d)).UL.drop p, Q e) ∧
        ∀ Y, (stageN ζ (i + d)).UR = Y ++ B → ∀ e ∈ Y, Q e := by
  intro d
  induction d with
  | zero => intro _ hA hU _; exact ⟨hU, hA⟩
  | succ d ih =>
    intro hB hA hU hC
    obtain ⟨ihU, ihY⟩ := ih (fun m h1 h2 => hB m h1 (by omega)) hA hU
      (fun t h1 h2 => hC t h1 (by omega))
    obtain ⟨Y, hY⟩ := hB (i + d) (by omega) (by omega)
    have hB' := hB (i + d + 1) (by omega) (by omega)
    have hCr : ∀ e, (stageN ζ (i + d)).E.length ≤ e → e < (stageN ζ (i + d + 1)).E.length → Q e :=
      fun e h1 h2 => hC (i + d + 1) (by omega) (by omega) e (cr_succ h1 h2)
    rw [show i + (d + 1) = i + d + 1 by omega]
    rw [stageN_succ413] at hB' hCr ⊢
    generalize stageN ζ (i + d) = s at ihU ihY hY hB' hCr ⊢
    rcases hz : ζ (i + d) with _ | ⟨x, y⟩
    · rw [hz] at hB' hCr
      simp only [KState.step] at hB' hCr ⊢
      cases hUR : s.UR with
      | nil =>
        obtain ⟨hE, hUL, hUR', -⟩ := KState.stepEast_nil_fields s hUR
        refine ⟨?_, ?_⟩
        · intro e he
          rw [hUL, List.drop_append] at he
          rcases List.mem_append.mp he with h1 | h1
          · exact ihU e h1
          · have h2 := List.mem_of_mem_drop h1
            rw [List.mem_singleton] at h2
            subst h2
            exact hCr _ le_rfl (by rw [hE]; simp)
        · intro Y' hY' e he
          rw [hUR'] at hY'
          have h2 : Y' = [] := (List.append_eq_nil_iff.mp hY'.symm).1
          subst h2
          simp at he
      | cons e0 UR' =>
        obtain ⟨hE, hUL, hUR', -⟩ := KState.stepEast_cons_fields s e0 UR' hUR
        rw [hUR] at hY
        cases Y with
        | nil =>
          exfalso
          rw [List.nil_append] at hY
          rw [hUR'] at hB'
          have h2 := hB'.length_le
          rw [hY] at h2
          simp at h2
        | cons y0 Y0 =>
          rw [List.cons_append, List.cons.injEq] at hY
          obtain ⟨rfl, hY0⟩ := hY
          have hQ := ihY (y0 :: Y0) (by rw [hUR, ← hY0]; simp)
          refine ⟨?_, ?_⟩
          · intro e he
            rw [hUL, List.drop_append] at he
            rcases List.mem_append.mp he with h1 | h1
            · exact ihU e h1
            · have h2 := List.mem_of_mem_drop h1
              rw [List.mem_singleton] at h2
              subst h2
              exact hQ _ (by simp)
          · intro Y' hY' e he
            rw [hUR', ← hY0] at hY'
            have h2 : Y0 = Y' := List.append_cancel_right hY'
            exact hQ e (by simp [h2, he])
    · rw [hz] at hB' hCr
      simp only [KState.step] at hB' hCr ⊢
      refine ⟨?_, ?_⟩
      · intro e he
        rw [KState.stepFace_UL, List.drop_append] at he
        rcases List.mem_append.mp he with h1 | h1
        · rw [List.drop_take] at h1
          exact ihU e (List.mem_of_mem_take h1)
        · have h2 := List.mem_of_mem_drop h1
          rw [List.mem_singleton] at h2
          subst h2
          exact hCr _ (by omega) (by rw [KState.face_len]; omega)
      · intro Y' hY' e he
        rw [KState.stepFace_UR, ← hY, ← List.append_assoc] at hY'
        have h2 := List.append_cancel_right hY'
        rw [← h2] at he
        rcases List.mem_append.mp he with h1 | h1
        · simp only [List.mem_map, List.mem_range] at h1
          obtain ⟨a, ha, rfl⟩ := h1
          exact hCr _ (by omega) (by rw [KState.face_len]; omega)
        · exact ihY Y hY.symm e h1

/-- The colour hypothesis at the start `N^R_k` of the `k`-th `S_1`-block. -/
def BlockH (ζ : ℕ → Step) (k : ℕ) : Prop :=
  S1c ζ (lamId ζ (NRk ζ k)) ∧ (∀ e ∈ (stageN ζ (NRk ζ k)).UR, S1c ζ e) ∧
    ∀ e ∈ (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1), ¬ S1c ζ e

/-- During the `k`-th `S_1`-block the block `Z` of `UL` and all of `UR` are `S_1`-created. -/
theorem s1_part {ζ : ℕ → Step} {k : ℕ} (h : BlockH ζ k) {t : ℕ} (h1 : NRk ζ k ≤ t) (h2 : t < NLk ζ k) :
    (∀ e ∈ (stageN ζ t).UL.drop ((stageN ζ (NRk ζ k)).UL.length - 1), S1c ζ e) ∧
      ∀ e ∈ (stageN ζ t).UR, S1c ζ e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have key := col_run ζ (NRk ζ k) ((stageN ζ (NRk ζ k)).UL.length - 1) (S1c ζ) [] d
    (fun _ _ _ => List.nil_suffix)
    (fun Y hY e he => h.2.1 e (by rw [hY]; simpa using he))
    (fun e he => by
      obtain ⟨X, hX⟩ := KState.rl_UL_split (inv_stageN ζ (NRk ζ k))
      rw [hX] at he
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.drop_left',
        List.mem_singleton] at he
      rw [he]
      exact h.1)
    (fun t' a b e he => ⟨t', ⟨k, by omega, by omega⟩, he⟩)
  exact ⟨key.1, fun e he => key.2 _ (by simp) e he⟩

/-- The face step at time `N^L_k`. -/
theorem NL_face {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ x y, ζ (NLk ζ k - 1) = Step.face x y ∧
      stageN ζ (NLk ζ k) = (stageN ζ (NLk ζ k - 1)).stepFace x y ∧
      KState.fj (stageN ζ (NLk ζ k - 1)) x ≤ (stageN ζ (NRk ζ k)).UL.length - 1 ∧
      (stageN ζ (NLk ζ k - 1)).UL.length - ((stageN ζ (NRk ζ k)).UL.length - 1) ≤ x := by
  obtain ⟨h1, h2, h3⟩ := NLk_spec hL k
  obtain ⟨x, y, hx, hz⟩ := NLk_step hL k
  obtain ⟨d, hd⟩ : ∃ d, NLk ζ k - 1 = NRk ζ k + d := ⟨NLk ζ k - 1 - NRk ζ k, by omega⟩
  obtain ⟨z0, Z, hZ, hlen, -⟩ := ul_stack_head ζ (NRk ζ k) d (fun m a b => by
    rcases Nat.eq_or_lt_of_le a with h | h
    · rw [← h]
    · exact h3 m h (by omega))
  rw [← hd] at hZ hlen
  have hL1 := Lw1_succ ζ (NLk ζ k - 1)
  rw [show NLk ζ k - 1 + 1 = NLk ζ k by omega, hz] at hL1
  simp only [Step.vec] at hL1
  have hxZ : Z.length + 1 ≤ x := by omega
  have hs : stageN ζ (NLk ζ k) = (stageN ζ (NLk ζ k - 1)).stepFace x y := by
    conv_lhs => rw [show NLk ζ k = NLk ζ k - 1 + 1 by omega, stageN_succ413, hz]
    rfl
  have hPl : ((stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1)).length =
      (stageN ζ (NRk ζ k)).UL.length - 1 := by simp
  have hk : (stageN ζ (NLk ζ k - 1)).UL.length =
      ((stageN ζ (NRk ζ k)).UL.length - 1) + (Z.length + 1) := by rw [hZ]; simp
  refine ⟨x, y, hz, hs, ?_, ?_⟩
  · unfold KState.fj KState.faceJ; omega
  · omega

/-- During the `k`-th `S_2`-block the upper-left list contains no `S_1`-created edge. -/
theorem s2_part {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k : ℕ} (h : BlockH ζ k) {t : ℕ} (h1 : NLk ζ k ≤ t) (h2 : t < NRk ζ (k + 1)) :
    ∀ e ∈ (stageN ζ t).UL, ¬ S1c ζ e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨x, y, hz, hs, hfj, -⟩ := NL_face hL k
  have hpos : 0 < NLk ζ k := (NLk_spec hL k).1.trans_le' (Nat.zero_le _)
  have hgt := Rw2_gt_between hL hR k
  have hT2 : T2 ζ (NLk ζ k) := ⟨k, le_rfl, NLk_lt_NRk hL hR k⟩
  have hlen : (stageN ζ (NLk ζ k)).E.length = (stageN ζ (NLk ζ k - 1)).E.length +
      KState.fm (stageN ζ (NLk ζ k - 1)) x + 1 + y := by rw [hs, KState.face_len]
  have hcrN : ∀ e, (stageN ζ (NLk ζ k - 1)).E.length ≤ e → e < (stageN ζ (NLk ζ k)).E.length →
      ¬ S1c ζ e := fun e a b => not_S1c hL hR (t := NLk ζ k) ⟨b, Or.inr a⟩ hT2
  have key := col_run ζ (NLk ζ k) 0 (fun e => ¬ S1c ζ e) (stageN ζ (NLk ζ k - 1)).UR d
    (fun m a b => by
      obtain ⟨d', hd'⟩ : ∃ d', m = (NLk ζ k - 1) + d' := ⟨m - (NLk ζ k - 1), by omega⟩
      obtain ⟨Y, hY, -, -⟩ := ur_stack ζ (NLk ζ k - 1) d' (fun m' c1 c2 => by
        rcases Nat.eq_or_lt_of_le c1 with h | h
        · rw [← h]
        · have := hgt m' (by omega) (by omega)
          omega)
      rw [hd', hY]
      exact List.suffix_append _ _)
    (fun Y hY e he => by
      rw [hs, KState.stepFace_UR] at hY
      have h3 := List.append_cancel_right hY
      rw [← h3] at he
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨a, ha, rfl⟩ := he
      exact hcrN _ (by omega) (by omega))
    (fun e he => by
      rw [List.drop_zero, hs, KState.stepFace_UL] at he
      rcases List.mem_append.mp he with h3 | h3
      · refine h.2.2 e ?_
        obtain ⟨d0, hd0⟩ : ∃ d0, NLk ζ k - 1 = NRk ζ k + d0 :=
          ⟨NLk ζ k - 1 - NRk ζ k, by have := (NLk_spec hL k).1; omega⟩
        obtain ⟨z0, Z, hZ, -, -⟩ := ul_stack_head ζ (NRk ζ k) d0 (fun m a b => by
          rcases Nat.eq_or_lt_of_le a with h | h
          · rw [← h]
          · exact (NLk_spec hL k).2.2 m h (by omega))
        rw [← hd0] at hZ
        have hPl : ((stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1)).length =
            (stageN ζ (NRk ζ k)).UL.length - 1 := by simp
        rw [hZ, List.take_append_of_le_length (by omega)] at h3
        exact List.mem_of_mem_take h3
      · rw [List.mem_singleton] at h3
        subst h3
        exact hcrN _ (by omega) (by omega))
    (fun t' a b e he => not_S1c hL hR he ⟨k, by omega, by omega⟩)
  intro e he
  exact key.1 e (by simpa using he)

/-- The upper-right list at the end of the `S_2`-block is the one at the end of the `S_1`-block. -/
theorem ur_end_S2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : (stageN ζ (NRk ζ (k + 1) - 1)).UR = (stageN ζ (NLk ζ k - 1)).UR := by
  obtain ⟨hlt, hv, -⟩ := NRk_spec hL hR k
  have hN := NRk_step_east hL hR k
  have hn0 : 0 < NLk ζ k := (NLk_spec hL k).1.trans_le' (Nat.zero_le _)
  have hgt := Rw2_gt_between hL hR k
  obtain ⟨d, hd⟩ : ∃ d, NRk ζ (k + 1) - 1 = (NLk ζ k - 1) + d :=
    ⟨NRk ζ (k + 1) - 1 - (NLk ζ k - 1), by omega⟩
  obtain ⟨Y, hY, hlen, -⟩ := ur_stack ζ (NLk ζ k - 1) d (fun m c1 c2 => by
    rcases Nat.eq_or_lt_of_le c1 with h | h
    · rw [← h]
    · have := hgt m (by omega) (by omega)
      omega)
  rw [← hd] at hY hlen
  have hRN : Rw2 ζ (NRk ζ (k + 1) - 1) = Rw2 ζ (NLk ζ k - 1) := by
    have a1 := Rw2_succ ζ (NRk ζ (k + 1) - 1)
    rw [show NRk ζ (k + 1) - 1 + 1 = NRk ζ (k + 1) by omega, hN] at a1
    simp only [Step.vec] at a1
    omega
  have hY0 : Y = [] := by
    rw [hRN] at hlen; simpa using hlen
  rw [hY, hY0, List.nil_append]

theorem blockH_zero {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : BlockH ζ 0 := by
  have hT : T1 ζ 0 := ⟨0, by rw [NRk_zero], by have := NRk_lt_NLk hL 0; rw [NRk_zero] at this; exact this⟩
  refine ⟨⟨0, hT, ?_⟩, ?_, ?_⟩
  · rw [NRk_zero]
    exact ⟨by simp [lamId, stageN, KState.init, KState.active], Or.inl rfl⟩
  · rw [NRk_zero]; simp [stageN, KState.init]
  · rw [NRk_zero]; simp [stageN, KState.init]

theorem blockH_succ {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k : ℕ} (h : BlockH ζ k) : BlockH ζ (k + 1) := by
  have hlt := NLk_lt_NRk hL hR k
  have hlt0 := NRk_lt_NLk hL k
  have hUL := s2_part hL hR h (t := NRk ζ (k + 1) - 1) (by omega) (by omega)
  have hUR : ∀ e ∈ (stageN ζ (NRk ζ (k + 1) - 1)).UR, S1c ζ e := by
    rw [ur_end_S2 hL hR k]
    exact (s1_part h (t := NLk ζ k - 1) (by omega) (by omega)).2
  have hT : T1 ζ (NRk ζ (k + 1)) := ⟨k + 1, le_rfl, NRk_lt_NLk hL (k + 1)⟩
  have hs : stageN ζ (NRk ζ (k + 1)) = (stageN ζ (NRk ζ (k + 1) - 1)).stepEast := by
    conv_lhs => rw [show NRk ζ (k + 1) = NRk ζ (k + 1) - 1 + 1 by omega, stageN_succ413,
      NRk_step_east hL hR k]
    rfl
  have hlam : lamId ζ (NRk ζ (k + 1)) = (stageN ζ (NRk ζ (k + 1) - 1)).stepEast.active := by
    unfold lamId; rw [hs]
  have hcr : ∀ e, (stageN ζ (NRk ζ (k + 1) - 1)).E.length ≤ e →
      e < (stageN ζ (NRk ζ (k + 1) - 1)).stepEast.E.length → S1c ζ e := fun e a b =>
    ⟨NRk ζ (k + 1), hT, by rw [hs]; exact b, Or.inr a⟩
  unfold BlockH
  rw [hlam, hs]
  generalize stageN ζ (NRk ζ (k + 1) - 1) = s at hUL hUR hcr
  cases hU : s.UR with
  | nil =>
    obtain ⟨hE, hUL', hUR', -⟩ := KState.stepEast_nil_fields s hU
    refine ⟨?_, ?_, ?_⟩
    · have : s.stepEast.active = s.E.length := by simp [KState.active, hUL']
      rw [this]
      exact hcr _ le_rfl (by rw [hE]; simp)
    · rw [hUR']; simp
    · intro e he
      rw [hUL'] at he
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.take_left'] at he
      exact hUL e he
  | cons e0 U' =>
    obtain ⟨hE, hUL', hUR', -⟩ := KState.stepEast_cons_fields s e0 U' hU
    refine ⟨?_, ?_, ?_⟩
    · have : s.stepEast.active = e0 := by simp [KState.active, hUL']
      rw [this]
      exact hUR e0 (by simp [hU])
    · intro e he
      rw [hUR'] at he
      exact hUR e (by simp [hU, he])
    · intro e he
      rw [hUL'] at he
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.take_left'] at he
      exact hUL e he

/-- **The colour invariant holds at the start of every block** (non-vacuity of `BlockH`). -/
theorem blockH_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : BlockH ζ k := by
  induction k with
  | zero => exact blockH_zero hL
  | succ k ih => exact blockH_succ hL hR ih

end BipolarBusemann.Internal.Section4

end
