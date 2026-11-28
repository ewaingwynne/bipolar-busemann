module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Dict
public import BipolarBusemann.Internal.Section4.Lemma413Main

/-!
# Lemma 4.13 (packet B3F): BR2, `M̂_{0,∞}` is the map built from the walk `Ẑ`

`lemma413_BR2`: if `L` and `R` are unbounded below, then `hatMap ζ = ballOfHalf (Zhat ζ)`;
`lemma413_BR2_ae`: almost surely `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))`.

The dictionary `DictB` between `stageN ζ k` and `stageN (Zhat ζ) (nS ζ k)` is carried along the times `k`
(`match_all`): during an `S_1`-block both walks make the same step (`Match1`, with the corresponding
upper-right lists and blocks `Z` of the upper-left lists); during an `S_2`-block the stage of `Ẑ` does not
move and the steps of `ζ` neither create an `S_1` edge nor activate one (`Match2`).  `stageMatch_all` then
gives the hypothesis of `BR2_of_match`.

`lemma413_beta_ae`, `lemma413_hatEdges_ae`: the almost sure forms of Property 2 (`β_0` is the union of the
blocks `Z_k`) and of Properties 1 and 3 (the edges of `M̂_{0,∞}` are the `S_1`-created edges).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

theorem idxSet_iff (ζ : ℕ → Step) (k : ℕ) : k ∈ IdxSet ζ ↔ T1 ζ (k + 1) := by
  show (∃ k0, (if k0 = 0 then 0 else NRk ζ k0 - 1) ≤ k ∧ k + 1 < NLk ζ k0) ↔
    ∃ k0, NRk ζ k0 ≤ k + 1 ∧ k + 1 < NLk ζ k0
  constructor
  · rintro ⟨k0, h1, h2⟩
    refine ⟨k0, ?_, h2⟩
    split_ifs at h1 with h0
    · subst h0; rw [NRk_zero]; omega
    · omega
  · rintro ⟨k0, h1, h2⟩
    refine ⟨k0, ?_, h2⟩
    split_ifs
    · omega
    · omega

theorem nS_zero (ζ : ℕ → Step) : nS ζ 0 = 0 := by
  classical
  unfold nS
  exact Nat.count_zero _

theorem nS_succ_of_T1 {ζ : ℕ → Step} {k : ℕ} (h : T1 ζ (k + 1)) :
    nS ζ (k + 1) = nS ζ k + 1 ∧ Zhat ζ (nS ζ k) = ζ k := by
  classical
  have hI := (idxSet_iff ζ k).mpr h
  constructor
  · unfold nS
    rw [Nat.count_succ, ite_pos413 hI]
  · unfold Zhat ph nS
    rw [Nat.nth_count hI]

theorem nS_succ_of_not_T1 {ζ : ℕ → Step} {k : ℕ} (h : ¬ T1 ζ (k + 1)) : nS ζ (k + 1) = nS ζ k := by
  classical
  have hI : ¬ k ∈ IdxSet ζ := fun h' => h ((idxSet_iff ζ k).mp h')
  unfold nS
  rw [Nat.count_succ, ite_neg413 hI, Nat.add_zero]

/-- The dictionary during an `S_1`-block. -/
def Match1 (ζ : ℕ → Step) (k0 k : ℕ) : Prop :=
  ∃ ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧
    (stageN ζ k).UR = (stageN (Zhat ζ) (nS ζ k)).UR.map ι ∧
    ∃ P Ph Zh, (stageN ζ k).UL = P ++ Zh.map ι ∧ (stageN (Zhat ζ) (nS ζ k)).UL = Ph ++ Zh ∧
      (Zh.length : ℤ) = Lw1 ζ k - Lw1 ζ (NRk ζ k0) + 1

/-- The dictionary during an `S_2`-block. -/
def Match2 (ζ : ℕ → Step) (k0 k : ℕ) : Prop :=
  ∃ ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧
    (stageN (Zhat ζ) (nS ζ k)).UR.map ι = (stageN ζ (NLk ζ k0 - 1)).UR

theorem match1_zero {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : Match1 ζ 0 0 := by
  have h0 : (0 : ℕ) ∈ {e | S1c ζ e} := by
    have := (blockH_zero hL).1
    rw [NRk_zero] at this
    simpa [lamId, stageN, KState.init, KState.active] using this
  unfold Match1
  rw [nS_zero]
  refine ⟨id, id, dictB_init _ h0, by simp [stageN, KState.init], [], [], [0],
    by simp [stageN, KState.init], by simp [stageN, KState.init], ?_⟩
  rw [NRk_zero]
  simp

theorem match1_step {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k0 k : ℕ}
    (h1 : NRk ζ k0 ≤ k) (h2 : k + 1 < NLk ζ k0) (h : Match1 ζ k0 k) : Match1 ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR, P, Ph, Zh, hUL, hULh, hlen⟩ := h
  have hT : T1 ζ (k + 1) := ⟨k0, by omega, h2⟩
  obtain ⟨hn, hz⟩ := nS_succ_of_T1 hT
  have hsh : stageN (Zhat ζ) (nS ζ (k + 1)) = (stageN (Zhat ζ) (nS ζ k)).step (ζ k) := by
    rw [hn, stageN_succ413, hz]
  have hD : ∀ e, (stageN ζ k).E.length ≤ e → e < ((stageN ζ k).step (ζ k)).E.length →
      e ∈ {e | S1c ζ e} := fun e a b => ⟨k + 1, hT, cr_succ a b⟩
  have hgh := KState.good_stageN (Zhat ζ) (nS ζ k)
  have hsk := sink_stageN ζ k
  have hshk := sink_stageN (Zhat ζ) (nS ζ k)
  have hL1 := Lw1_succ ζ k
  have hge := (NLk_spec hL k0).2.2 (k + 1) (by omega) h2
  unfold Match1
  rw [hsh, stageN_succ413]
  generalize stageN ζ k = s at hd hUR hUL hD hsk
  generalize stageN (Zhat ζ) (nS ζ k) = sh at hd hUR hULh hgh hshk
  rcases hz' : ζ k with _ | ⟨x, y⟩
  · rw [hz'] at hD hL1
    simp only [KState.step] at hD ⊢
    simp only [Step.vec] at hL1
    obtain ⟨ι', ν', hd', hUR', hag, a, hULh', hUL'⟩ := dict_stepEast hgh hd hUR hsk hshk hD
    have hZ : Zh.map ι' = Zh.map ι :=
      List.map_congr_left fun b hb => hag b (hgh.inv.wf.lt b (by simp [hULh, hb]))
    refine ⟨ι', ν', hd', hUR', P, Ph, Zh ++ [a], ?_, ?_, ?_⟩
    · rw [hUL', hUL, List.map_append, hZ]; simp
    · rw [hULh', hULh]; simp
    · simp only [List.length_append, List.length_singleton]; push_cast; omega
  · rw [hz'] at hD hL1
    simp only [KState.step] at hD ⊢
    simp only [Step.vec] at hL1
    have hx : x < Zh.length := by omega
    obtain ⟨ι', ν', hd', hUR', hag, Zh', hUL', hULh', hl'⟩ :=
      dict_stepFace hgh hd hUR hUL hULh y hx hD
    refine ⟨ι', ν', hd', hUR', P, Ph, Zh', hUL', hULh', ?_⟩
    rw [hl']
    push_cast [Nat.cast_sub hx.le]
    omega

/-- A step outside the `S_1` times keeps the dictionary. -/
theorem match_other {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k : ℕ} (hnT : ¬ T1 ζ (k + 1)) {ι ν : ℕ → ℕ}
    (hd : DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν)
    (hne : ζ k = Step.east → (stageN ζ k).UR ≠ [])
    (hpop : ζ k = Step.east → ∀ e u, (stageN ζ k).UR = e :: u →
      ∀ a, a < (stageN (Zhat ζ) (nS ζ k)).E.length → ι a ≠ e) :
    DictB (stageN ζ (k + 1)) (stageN (Zhat ζ) (nS ζ (k + 1))) {e | S1c ζ e} ι ν := by
  rw [nS_succ_of_not_T1 hnT]
  have hT2 : T2 ζ (k + 1) := by
    rcases T1_or_T2 hL hR (k + 1) with h | h
    · exact absurd h hnT
    · exact h
  exact dict_stepOther hd (ζ k) hne hpop (fun e a b => not_S1c hL hR (cr_succ a b) hT2)

theorem match1_to_2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (hk : k + 1 = NLk ζ k0) (h : Match1 ζ k0 k) : Match2 ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR, -⟩ := h
  have hT2 : T2 ζ (k + 1) := ⟨k0, by omega, by have := NLk_lt_NRk hL hR k0; omega⟩
  have hnT : ¬ T1 ζ (k + 1) := fun h' => T1_not_T2 hL hR h' hT2
  obtain ⟨x, y, -, hz⟩ := NLk_step hL k0
  rw [show NLk ζ k0 - 1 = k by omega] at hz
  refine ⟨ι, ν, match_other hL hR hnT hd (by rw [hz]; intro h'; cases h')
    (by rw [hz]; intro h'; cases h'), ?_⟩
  rw [nS_succ_of_not_T1 hnT, show NLk ζ k0 - 1 = k by omega]
  exact hUR.symm

theorem match2_step {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (h1 : NLk ζ k0 ≤ k) (h2 : k + 1 < NRk ζ (k0 + 1)) (h : Match2 ζ k0 k) :
    Match2 ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR⟩ := h
  have hT2 : T2 ζ (k + 1) := ⟨k0, by omega, h2⟩
  have hnT : ¬ T1 ζ (k + 1) := fun h' => T1_not_T2 hL hR h' hT2
  have hpos : 0 < NLk ζ k0 := (NLk_spec hL k0).1.trans_le' (Nat.zero_le _)
  have hgt := Rw2_gt_between hL hR k0
  refine ⟨ι, ν, match_other hL hR hnT hd ?_ ?_, by rw [nS_succ_of_not_T1 hnT]; exact hUR⟩
  · intro hz hU
    obtain ⟨d, hd'⟩ : ∃ d, k = (NLk ζ k0 - 1) + d := ⟨k - (NLk ζ k0 - 1), by omega⟩
    obtain ⟨Y, hY, hlen, -⟩ := ur_stack ζ (NLk ζ k0 - 1) d (fun m c1 c2 => by
      rcases Nat.eq_or_lt_of_le c1 with h | h
      · rw [← h]
      · have := hgt m (by omega) (by omega)
        omega)
    rw [← hd'] at hY hlen
    have a1 := Rw2_succ ζ k
    rw [hz] at a1
    simp only [Step.vec] at a1
    have a2 := hgt (k + 1) (by omega) h2
    rw [hU] at hY
    have hY0 : Y = [] := (List.append_eq_nil_iff.mp hY.symm).1
    rw [hY0] at hlen
    simp only [List.length_nil, Nat.cast_zero] at hlen
    omega
  · intro hz e u hU a ha hia
    have hs : stageN ζ (k + 1) = (stageN ζ k).stepEast := by
      rw [stageN_succ413, hz]; rfl
    obtain ⟨-, hUL, -⟩ := KState.stepEast_cons_fields _ e u hU
    have hmem : e ∈ (stageN ζ (k + 1)).UL := by rw [hs, hUL]; simp
    have hnot := s2_part hL hR (blockH_all hL hR k0) (t := k + 1) (by omega) h2 e hmem
    have := (hd.rng a ha).2
    rw [hia] at this
    exact hnot this

theorem match2_to_1 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (hk : k + 1 = NRk ζ (k0 + 1)) (h : Match2 ζ k0 k) : Match1 ζ (k0 + 1) (k + 1) := by
  obtain ⟨ι, ν, hd, hURh⟩ := h
  have hT : T1 ζ (k + 1) := ⟨k0 + 1, by omega, by have := NRk_lt_NLk hL (k0 + 1); omega⟩
  obtain ⟨hn, hz⟩ := nS_succ_of_T1 hT
  have heast : ζ k = Step.east := by
    have := NRk_step_east hL hR k0
    rwa [show NRk ζ (k0 + 1) - 1 = k by omega] at this
  have hUR : (stageN ζ k).UR = (stageN (Zhat ζ) (nS ζ k)).UR.map ι := by
    have := ur_end_S2 hL hR k0
    rw [show NRk ζ (k0 + 1) - 1 = k by omega] at this
    rw [this, hURh]
  have hsh : stageN (Zhat ζ) (nS ζ (k + 1)) = (stageN (Zhat ζ) (nS ζ k)).stepEast := by
    rw [hn, stageN_succ413, hz, heast]; rfl
  have hss : stageN ζ (k + 1) = (stageN ζ k).stepEast := by
    rw [stageN_succ413, heast]; rfl
  have hD : ∀ e, (stageN ζ k).E.length ≤ e → e < (stageN ζ k).stepEast.E.length →
      e ∈ {e | S1c ζ e} := fun e a b => ⟨k + 1, hT, cr_succ a (by rw [hss]; exact b)⟩
  obtain ⟨ι', ν', hd', hUR', -, a, hULh', hUL'⟩ := dict_stepEast
    (KState.good_stageN (Zhat ζ) (nS ζ k)) hd hUR (sink_stageN ζ k)
    (sink_stageN (Zhat ζ) (nS ζ k)) hD
  unfold Match1
  rw [hsh, hss]
  refine ⟨ι', ν', hd', hUR', (stageN ζ k).UL, (stageN (Zhat ζ) (nS ζ k)).UL, [a], ?_, hULh', ?_⟩
  · rw [hUL']; simp
  · rw [hk]; simp

/-- **The dictionary at every time.** -/
theorem match_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    ∀ k0, (∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1 ζ k0 k) ∧
      (∀ k, NLk ζ k0 ≤ k → k < NRk ζ (k0 + 1) → Match2 ζ k0 k) := by
  have blk : ∀ k0, Match1 ζ k0 (NRk ζ k0) →
      (∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1 ζ k0 k) ∧
      (∀ k, NLk ζ k0 ≤ k → k < NRk ζ (k0 + 1) → Match2 ζ k0 k) := by
    intro k0 h0
    have hlt := NRk_lt_NLk hL k0
    have A : ∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1 ζ k0 k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact h0
      | succ k hk ih => intro hl; exact match1_step hL hk hl (ih (by omega))
    refine ⟨A, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have := match1_to_2 hL hR (k := NLk ζ k0 - 1) (by omega) (A _ (by omega) (by omega))
      rwa [show NLk ζ k0 - 1 + 1 = NLk ζ k0 by omega] at this
    | succ k hk ih => intro hl; exact match2_step hL hR hk hl (ih (by omega))
  intro k0
  induction k0 with
  | zero => exact blk 0 (by rw [NRk_zero]; exact match1_zero hL)
  | succ k0 ih =>
    have hlt := NLk_lt_NRk hL hR k0
    have := match2_to_1 hL hR (k := NRk ζ (k0 + 1) - 1) (by omega) (ih.2 _ (by omega) (by omega))
    rw [show NRk ζ (k0 + 1) - 1 + 1 = NRk ζ (k0 + 1) by omega] at this
    exact blk (k0 + 1) this

/-- **The stage of `Ẑ` is the restriction of the stage of `Z` to the `S_1`-created edges.** -/
theorem stageMatch_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    ∃ ι, StageMatch (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι := by
  rcases T1_or_T2 hL hR k with ⟨k0, a, b⟩ | ⟨k0, a, b⟩
  · obtain ⟨ι, ν, hd, -⟩ := (match_all hL hR k0).1 k a b
    exact ⟨ι, stageMatch_of_dict (KState.good_stageN ζ k) (KState.good_stageN _ _) hd⟩
  · obtain ⟨ι, ν, hd, -⟩ := (match_all hL hR k0).2 k a b
    exact ⟨ι, stageMatch_of_dict (KState.good_stageN ζ k) (KState.good_stageN _ _) hd⟩

/-- **BR2 (Lemma 4.13, last statement), deterministic form.**  If `L` and `R` are unbounded below, the
quadrant submap `M̂_{0,∞}` is the map built from the concatenated walk `Ẑ`. -/
theorem lemma413_BR2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : hatMap ζ = ballOfHalf (Zhat ζ) :=
  BR2_of_match hL hR (stageMatch_all hL hR)

/-- **BR2.**  Almost surely `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))`. -/
theorem lemma413_BR2_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0)) := by
  filter_upwards [ae_oscZ W] with ξ hO
  exact lemma413_BR2 (hL_of_oscZ hO) (hR_of_oscZ hO)

/-- **Property 2, almost surely.**  `β_0` is the union of the blocks `Z_k = ∂^L M_{N^R_k, N^L_k - 1}`, and
its `n`-th edge is `bedge n`. -/
theorem lemma413_beta_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, betaEdgesHalf (shiftSeq ξ 0) = {f | ∃ k, f ∈ Zblk (shiftSeq ξ 0) k} ∧
      ∀ n, leftPathHalf (shiftSeq ξ 0) n (endId (shiftSeq ξ 0) 0 false) =
        some (bedge (shiftSeq ξ 0) n) := by
  filter_upwards [ae_oscZ W] with ξ hO
  exact ⟨betaEdgesHalf_eq (hL_of_oscZ hO) (hR_of_oscZ hO),
    leftPathHalf_bedge (hL_of_oscZ hO) (hR_of_oscZ hO)⟩

/-- **Properties 1 and 3, almost surely.**  The edges of `M̂_{0,∞}` are the edges created at the `S_1`
times. -/
theorem lemma413_hatEdges_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, {e | IsActiveEdge (shiftSeq ξ 0) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ 0) (betaEdgesHalf (shiftSeq ξ 0)) false} =
      {e | S1c (shiftSeq ξ 0) e} := by
  filter_upwards [ae_oscZ W] with ξ hO
  exact hatEdges_eq_S1c (hL_of_oscZ hO) (hR_of_oscZ hO)

end BipolarBusemann.Internal.Section4

end
