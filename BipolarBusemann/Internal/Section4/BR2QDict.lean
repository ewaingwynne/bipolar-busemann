module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413BR2

/-!
# BR2 at the quiver level (packet BR2+), part 1: the canonical dictionary

The committed dictionary `match_all` of `Lemma413BR2` gives, for every time `k`, *some* edge map `ι` and vertex map `ν`
(`DictB`) between `stageN ζ k` and `stageN (Zhat ζ) (nS ζ k)`; it does not say which.  Here the invariant is
strengthened by the canonical identification of the active edges, `CanonQ ζ k ι`:
`ι (λ̂_i) = λ_{jdict ζ i}` for all `i ≤ nS ζ k`, where `λ̂_i = lamId (Zhat ζ) i`.

* `canonQ_all`: for every `k` there are `ι ν` with `DictB` and `CanonQ ζ k ι`;
* `canon_exists`: for every `i` there are `k, ι, ν` with `DictB`, `CanonQ` and `i ≤ nS ζ k`, `jdict ζ i ≤ k`.

The step lemmas replay the proofs of `Lemma413BR2` (`match1_step`, `match_other`, `match1_to_2`, `match2_step`,
`match2_to_1`) with the extra conjunct; the committed lemmas are used for the dictionary itself.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

/-- The canonical identification of the active edges of `Ẑ` with the active edges of `ζ`:
`λ̂_i ↦ λ_{jdict ζ i}`, for the `i` created by time `k`. -/
def CanonQ (ζ : ℕ → Step) (k : ℕ) (ι : ℕ → ℕ) : Prop :=
  ∀ i ≤ nS ζ k, ι (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i)

theorem canonQ_of_nS_eq {ζ : ℕ → Step} {k k' : ℕ} {ι : ℕ → ℕ} (h : nS ζ k' = nS ζ k)
    (hC : CanonQ ζ k ι) : CanonQ ζ k' ι := fun i hi => hC i (h ▸ hi)

theorem lamId_zero' (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, KState.active]

theorem jdict_zero (ζ : ℕ → Step) : jdict ζ 0 = 0 := by simp [jdict]

theorem ph_nS {ζ : ℕ → Step} {k : ℕ} (hT : T1 ζ (k + 1)) : ph ζ (nS ζ k) = k := by
  classical
  have hI := (idxSet_iff ζ k).mpr hT
  unfold ph nS
  exact Nat.nth_count hI

theorem jdict_nS_succ {ζ : ℕ → Step} {k : ℕ} (hT : T1 ζ (k + 1)) : jdict ζ (nS ζ k + 1) = k + 1 := by
  unfold jdict
  simp [ph_nS hT]

/-- The step of the canonical invariant over an `S_1` step. -/
theorem canonQ_step {ζ : ℕ → Step} {k : ℕ} (hT : T1 ζ (k + 1)) {ι ι' : ℕ → ℕ}
    (hC : CanonQ ζ k ι)
    (hag : ∀ a, a < (stageN (Zhat ζ) (nS ζ k)).E.length → ι' a = ι a)
    (hact : ι' ((stageN (Zhat ζ) (nS ζ k)).step (ζ k)).active = ((stageN ζ k).step (ζ k)).active) :
    CanonQ ζ (k + 1) ι' := by
  obtain ⟨hn, -⟩ := nS_succ_of_T1 hT
  intro i hi
  rw [hn] at hi
  rcases Nat.lt_or_ge i (nS ζ k + 1) with h | h
  · have h' : i ≤ nS ζ k := by omega
    rw [hag _ (lt_of_lt_of_le (KState.lamId_lt _ i) (KState.stageN_E_mono _ h'))]
    exact hC i h'
  · have : i = nS ζ k + 1 := by omega
    subst this
    rw [jdict_nS_succ hT]
    have e1 : lamId (Zhat ζ) (nS ζ k + 1) =
        ((stageN (Zhat ζ) (nS ζ k)).step (ζ k)).active := by
      have : stageN (Zhat ζ) (nS ζ k + 1) = (stageN (Zhat ζ) (nS ζ k)).step (ζ k) := by
        rw [stageN_succ413]
        have := (nS_succ_of_T1 hT).2
        rw [this]
      exact congrArg KState.active this
    rw [e1]
    exact hact

/-- The dictionary during an `S_1`-block, with the canonical identification. -/
def Match1Q (ζ : ℕ → Step) (k0 k : ℕ) : Prop :=
  ∃ ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧
    (stageN ζ k).UR = (stageN (Zhat ζ) (nS ζ k)).UR.map ι ∧
    ∃ P Ph Zh, (stageN ζ k).UL = P ++ Zh.map ι ∧ (stageN (Zhat ζ) (nS ζ k)).UL = Ph ++ Zh ∧
      (Zh.length : ℤ) = Lw1 ζ k - Lw1 ζ (NRk ζ k0) + 1 ∧ CanonQ ζ k ι

/-- The dictionary during an `S_2`-block, with the canonical identification. -/
def Match2Q (ζ : ℕ → Step) (k0 k : ℕ) : Prop :=
  ∃ ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧
    (stageN (Zhat ζ) (nS ζ k)).UR.map ι = (stageN ζ (NLk ζ k0 - 1)).UR ∧ CanonQ ζ k ι

theorem match1Q_zero {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : Match1Q ζ 0 0 := by
  have h0 : (0 : ℕ) ∈ {e | S1c ζ e} := by
    have := (blockH_zero hL).1
    rw [NRk_zero] at this
    simpa [lamId, stageN, KState.init, KState.active] using this
  unfold Match1Q
  rw [nS_zero]
  refine ⟨id, id, dictB_init _ h0, by simp [stageN, KState.init], [], [], [0],
    by simp [stageN, KState.init], by simp [stageN, KState.init], ?_, ?_⟩
  · rw [NRk_zero]
    simp
  · intro i hi
    have h00 := nS_zero ζ
    have : i = 0 := by omega
    subst this
    simp [lamId_zero', jdict_zero]

theorem match1Q_step {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k0 k : ℕ}
    (h1 : NRk ζ k0 ≤ k) (h2 : k + 1 < NLk ζ k0) (h : Match1Q ζ k0 k) : Match1Q ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR, P, Ph, Zh, hUL, hULh, hlen, hC⟩ := h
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
  have key : ∀ ι', (∀ a, a < (stageN (Zhat ζ) (nS ζ k)).E.length → ι' a = ι a) →
      ι' ((stageN (Zhat ζ) (nS ζ k)).step (ζ k)).active = ((stageN ζ k).step (ζ k)).active →
      CanonQ ζ (k + 1) ι' := fun ι' hag hact => canonQ_step hT hC hag hact
  unfold Match1Q
  rw [hsh, stageN_succ413]
  generalize stageN ζ k = s at hd hUR hUL hD hsk key
  generalize stageN (Zhat ζ) (nS ζ k) = sh at hd hUR hULh hgh hshk key
  rcases hz' : ζ k with _ | ⟨x, y⟩
  · rw [hz'] at hD hL1 key
    simp only [KState.step] at hD key ⊢
    simp only [Step.vec] at hL1
    obtain ⟨ι', ν', hd', hUR', hag, a, hULh', hUL'⟩ := dict_stepEast hgh hd hUR hsk hshk hD
    have hZ : Zh.map ι' = Zh.map ι :=
      List.map_congr_left fun b hb => hag b (hgh.inv.wf.lt b (by simp [hULh, hb]))
    refine ⟨ι', ν', hd', hUR', P, Ph, Zh ++ [a], ?_, ?_, ?_, key ι' hag ?_⟩
    · rw [hUL', hUL, List.map_append, hZ]; simp
    · rw [hULh', hULh]; simp
    · simp only [List.length_append, List.length_singleton]; push_cast; omega
    · simp [KState.active, hUL', hULh']
  · rw [hz'] at hD hL1 key
    simp only [KState.step] at hD key ⊢
    simp only [Step.vec] at hL1
    have hx : x < Zh.length := by omega
    obtain ⟨ι', ν', hd', hUR', hag, Zh', hUL', hULh', hl'⟩ :=
      dict_stepFace hgh hd hUR hUL hULh y hx hD
    have hne : Zh' ≠ [] := by
      intro h0
      rw [h0] at hl'
      simp only [List.length_nil] at hl'
      omega
    refine ⟨ι', ν', hd', hUR', P, Ph, Zh', hUL', hULh', ?_, key ι' hag ?_⟩
    · rw [hl']
      push_cast [Nat.cast_sub hx.le]
      omega
    · obtain ⟨Zl, c, hc⟩ := List.eq_nil_or_concat Zh' |>.resolve_left hne
      simp [KState.active, hUL', hULh', hc]

theorem match1Q_to_2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (hk : k + 1 = NLk ζ k0) (h : Match1Q ζ k0 k) : Match2Q ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR, P, Ph, Zh, hUL, hULh, hlen, hC⟩ := h
  have hT2 : T2 ζ (k + 1) := ⟨k0, by omega, by have := NLk_lt_NRk hL hR k0; omega⟩
  have hnT : ¬ T1 ζ (k + 1) := fun h' => T1_not_T2 hL hR h' hT2
  obtain ⟨x, y, -, hz⟩ := NLk_step hL k0
  rw [show NLk ζ k0 - 1 = k by omega] at hz
  have hn := nS_succ_of_not_T1 hnT
  refine ⟨ι, ν, match_other hL hR hnT hd (by rw [hz]; intro h'; cases h')
    (by rw [hz]; intro h'; cases h'), ?_, canonQ_of_nS_eq hn hC⟩
  rw [hn, show NLk ζ k0 - 1 = k by omega]
  exact hUR.symm

theorem match2Q_step {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (h1 : NLk ζ k0 ≤ k) (h2 : k + 1 < NRk ζ (k0 + 1)) (h : Match2Q ζ k0 k) :
    Match2Q ζ k0 (k + 1) := by
  obtain ⟨ι, ν, hd, hUR, hC⟩ := h
  have h0 : Match2 ζ k0 k := ⟨ι, ν, hd, hUR⟩
  obtain ⟨ι2, ν2, hd2, hUR2⟩ := match2_step hL hR h1 h2 h0
  have hT2 : T2 ζ (k + 1) := ⟨k0, by omega, h2⟩
  have hnT : ¬ T1 ζ (k + 1) := fun h' => T1_not_T2 hL hR h' hT2
  -- the committed step keeps `ι` (it is `match_other`); recover this by reproving it
  have hpos : 0 < NLk ζ k0 := (NLk_spec hL k0).1.trans_le' (Nat.zero_le _)
  have hgt := Rw2_gt_between hL hR k0
  refine ⟨ι, ν, match_other hL hR hnT hd ?_ ?_, by rw [nS_succ_of_not_T1 hnT]; exact hUR,
    canonQ_of_nS_eq (nS_succ_of_not_T1 hnT) hC⟩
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

theorem match2Q_to_1 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k0 k : ℕ} (hk : k + 1 = NRk ζ (k0 + 1)) (h : Match2Q ζ k0 k) :
    Match1Q ζ (k0 + 1) (k + 1) := by
  obtain ⟨ι, ν, hd, hURh, hC⟩ := h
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
  obtain ⟨ι', ν', hd', hUR', hag, a, hULh', hUL'⟩ := dict_stepEast
    (KState.good_stageN (Zhat ζ) (nS ζ k)) hd hUR (sink_stageN ζ k)
    (sink_stageN (Zhat ζ) (nS ζ k)) hD
  have hC' : CanonQ ζ (k + 1) ι' := by
    refine canonQ_step hT hC hag ?_
    have e1 : (stageN (Zhat ζ) (nS ζ k)).step (ζ k) = (stageN (Zhat ζ) (nS ζ k)).stepEast := by
      rw [heast]; rfl
    have e2 : (stageN ζ k).step (ζ k) = (stageN ζ k).stepEast := by rw [heast]; rfl
    rw [e1, e2]
    simp [KState.active, hUL', hULh']
  unfold Match1Q
  rw [hsh, hss]
  refine ⟨ι', ν', hd', hUR', (stageN ζ k).UL, (stageN (Zhat ζ) (nS ζ k)).UL, [a], ?_, hULh', ?_, ?_⟩
  · rw [hUL']; simp
  · rw [hk]; simp
  · exact hC'

/-- **The canonical dictionary at every time.** -/
theorem matchQ_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    ∀ k0, (∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1Q ζ k0 k) ∧
      (∀ k, NLk ζ k0 ≤ k → k < NRk ζ (k0 + 1) → Match2Q ζ k0 k) := by
  have blk : ∀ k0, Match1Q ζ k0 (NRk ζ k0) →
      (∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1Q ζ k0 k) ∧
      (∀ k, NLk ζ k0 ≤ k → k < NRk ζ (k0 + 1) → Match2Q ζ k0 k) := by
    intro k0 h0
    have hlt := NRk_lt_NLk hL k0
    have A : ∀ k, NRk ζ k0 ≤ k → k < NLk ζ k0 → Match1Q ζ k0 k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact h0
      | succ k hk ih => intro hl; exact match1Q_step hL hk hl (ih (by omega))
    refine ⟨A, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have := match1Q_to_2 hL hR (k := NLk ζ k0 - 1) (by omega) (A _ (by omega) (by omega))
      rwa [show NLk ζ k0 - 1 + 1 = NLk ζ k0 by omega] at this
    | succ k hk ih => intro hl; exact match2Q_step hL hR hk hl (ih (by omega))
  intro k0
  induction k0 with
  | zero => exact blk 0 (by rw [NRk_zero]; exact match1Q_zero hL)
  | succ k0 ih =>
    have hlt := NLk_lt_NRk hL hR k0
    have := match2Q_to_1 hL hR (k := NRk ζ (k0 + 1) - 1) (by omega) (ih.2 _ (by omega) (by omega))
    rw [show NRk ζ (k0 + 1) - 1 + 1 = NRk ζ (k0 + 1) by omega] at this
    exact blk (k0 + 1) this

/-- **At every time `k` there is a dictionary with the canonical identification of the active edges.** -/
theorem canonQ_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    ∃ ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧ CanonQ ζ k ι := by
  rcases T1_or_T2 hL hR k with ⟨k0, a, b⟩ | ⟨k0, a, b⟩
  · obtain ⟨ι, ν, hd, -, -, -, -, -, -, -, hC⟩ := (matchQ_all hL hR k0).1 k a b
    exact ⟨ι, ν, hd, hC⟩
  · obtain ⟨ι, ν, hd, -, hC⟩ := (matchQ_all hL hR k0).2 k a b
    exact ⟨ι, ν, hd, hC⟩

end BipolarBusemann.Internal.Section4

end
