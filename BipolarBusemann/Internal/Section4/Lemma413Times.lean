module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43Final

/-!
# Lemma 4.13 (packet B3), walk level: the times `N_k^R`, `N_k^L`

For a step sequence `ζ` (so `Z = ZwalkN ζ`, the step `Z(n) - Z(n-1)` being `ζ (n-1)`), the stopping times
(4.7) of the paper are, with the index shifted by one (`NRk ζ k` is the paper's `N_{k+1}^R`):

* `NRk ζ 0 = 0`, `NLk ζ k = min {n ≥ NRk ζ k + 1 : L(n) ≤ L(NRk ζ k) - 1}` (taken literally, with `≤`);
* `NRk ζ (k+1) = min {n ≥ NLk ζ k + 1 : R(n) = R(NLk ζ k - 1) - 1}`.

On the event that `L` and `R` are unbounded below (`hL`, `hR`, which hold almost surely by `ae_oscZ`) all of
them are finite, the order `NRk k < NLk k < NRk (k+1)` holds, the step at `NRk (k+1)` is `east`
(= `(1, -1)`, (4.8), property 4), and the intervals `[NRk k, NLk k)` (set `S_1`) and
`[NLk k, NRk (k+1))` (set `S_2`) partition `ℕ`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The first `m ≥ a` with `R(m) = c` (`0` if there is none). -/
noncomputable def rHit (ζ : ℕ → Step) (a : ℕ) (c : ℤ) : ℕ := by
  classical
  exact if h : ∃ m, a ≤ m ∧ Rw2 ζ m = c then Nat.find h else 0

/-- The first strict descent time of `L` after `t` (`0` if there is none): `N^L` of (4.7). -/
noncomputable def nlOf (ζ : ℕ → Step) (t : ℕ) : ℕ := (descTime ζ t).getD 0

/-- The times `N^R` of (4.7), shifted: `NRk ζ k` is the paper's `N^R_{k+1}`. -/
noncomputable def NRk (ζ : ℕ → Step) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rHit ζ (nlOf ζ (NRk ζ k) + 1) (Rw2 ζ (nlOf ζ (NRk ζ k) - 1) - 1)

/-- The times `N^L` of (4.7), shifted: `NLk ζ k` is the paper's `N^L_{k+1}`. -/
noncomputable def NLk (ζ : ℕ → Step) (k : ℕ) : ℕ := nlOf ζ (NRk ζ k)

theorem NRk_zero (ζ : ℕ → Step) : NRk ζ 0 = 0 := rfl

theorem NRk_succ (ζ : ℕ → Step) (k : ℕ) :
    NRk ζ (k + 1) = rHit ζ (NLk ζ k + 1) (Rw2 ζ (NLk ζ k - 1) - 1) := rfl

theorem Rw2_succ (ζ : ℕ → Step) (n : ℕ) : Rw2 ζ (n + 1) = Rw2 ζ n + (ζ n).vec.2 := by
  simp [Rw2, ZwalkN_succ]

theorem Lw1_succ (ζ : ℕ → Step) (n : ℕ) : Lw1 ζ (n + 1) = Lw1 ζ n + (ζ n).vec.1 := by
  simp [Lw1, ZwalkN_succ]

/-- `R` is downward skip free: `R(n+1) ≥ R(n) - 1`, with equality exactly for an east step. -/
theorem Rw2_step_ge (ζ : ℕ → Step) (n : ℕ) : Rw2 ζ n - 1 ≤ Rw2 ζ (n + 1) := by
  rw [Rw2_succ]
  cases h : ζ n <;> simp [Step.vec]
  omega

theorem Rw2_step_eq_east {ζ : ℕ → Step} {n : ℕ} (h : Rw2 ζ (n + 1) = Rw2 ζ n - 1) : ζ n = Step.east := by
  rw [Rw2_succ] at h
  cases hz : ζ n with
  | east => rfl
  | face x y => rw [hz] at h; simp [Step.vec] at h; omega

theorem Lw1_step_lt {ζ : ℕ → Step} {n : ℕ} (h : Lw1 ζ (n + 1) < Lw1 ζ n) : ∃ x y, x ≠ 0 ∧ ζ n = Step.face x y := by
  rw [Lw1_succ] at h
  cases hz : ζ n with
  | east => rw [hz] at h; simp [Step.vec] at h
  | face x y =>
    rw [hz] at h
    simp only [Step.vec] at h
    exact ⟨x, y, by omega, rfl⟩

/-- Discrete intermediate value theorem for the downward skip-free walk `R`. -/
theorem rHit_exists {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {a : ℕ} {c : ℤ} (h0 : c ≤ Rw2 ζ a) :
    ∃ m, a ≤ m ∧ Rw2 ζ m = c := by
  classical
  rcases h0.eq_or_lt with h | h
  · exact ⟨a, le_rfl, h.symm⟩
  obtain ⟨n, hn⟩ := hR (min c ((Finset.range (a + 1)).inf' ⟨0, by simp⟩ (Rw2 ζ)) - 1)
  have hna : a < n := by
    by_contra hle
    push Not at hle
    have h1 : (Finset.range (a + 1)).inf' ⟨0, by simp⟩ (Rw2 ζ) ≤ Rw2 ζ n :=
      Finset.inf'_le _ (by simp; omega)
    have := min_le_right c ((Finset.range (a + 1)).inf' ⟨0, by simp⟩ (Rw2 ζ))
    omega
  have hn' : Rw2 ζ n ≤ c := by have := min_le_left c ((Finset.range (a + 1)).inf' ⟨0, by simp⟩ (Rw2 ζ)); omega
  have hex : ∃ d, Rw2 ζ (a + d) ≤ c := ⟨n - a, by rw [show a + (n - a) = n by omega]; exact hn'⟩
  have hd0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this; simp at this; omega
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 : c < Rw2 ζ (a + d) := by
    have := Nat.find_min hex (show d < Nat.find hex by omega)
    push Not at this; exact this
  have h2 : Rw2 ζ (a + (d + 1)) ≤ c := by have := Nat.find_spec hex; rw [hd] at this; exact this
  have h3 := Rw2_step_ge ζ (a + d)
  refine ⟨a + (d + 1), by omega, ?_⟩
  rw [show a + (d + 1) = a + d + 1 by omega] at h2 ⊢
  omega

theorem rHit_spec {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {a : ℕ} {c : ℤ} (h : c ≤ Rw2 ζ a) :
    a ≤ rHit ζ a c ∧ Rw2 ζ (rHit ζ a c) = c ∧ ∀ m, a ≤ m → m < rHit ζ a c → Rw2 ζ m ≠ c := by
  classical
  have hex := rHit_exists hR h
  unfold rHit
  have hex' : ∃ m, a ≤ m ∧ Rw2 ζ m = c := hex
  rw [dite_eq_left_of_eq_true (eq_true hex')]
  refine ⟨(Nat.find_spec hex').1, (Nat.find_spec hex').2, fun m hm hlt hc => ?_⟩
  exact Nat.find_min hex' hlt ⟨hm, hc⟩

theorem descTime_exists {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (t : ℕ) :
    ∃ j, t < j ∧ Lw1 ζ j < Lw1 ζ t := by
  obtain ⟨n, hn⟩ := hL (min (Lw1 ζ t) ((Finset.range (t + 1)).inf' ⟨0, by simp⟩ (Lw1 ζ)) - 1)
  have hnt : t < n := by
    by_contra hle
    push Not at hle
    have h1 : (Finset.range (t + 1)).inf' ⟨0, by simp⟩ (Lw1 ζ) ≤ Lw1 ζ n :=
      Finset.inf'_le _ (by simp; omega)
    have := min_le_right (Lw1 ζ t) ((Finset.range (t + 1)).inf' ⟨0, by simp⟩ (Lw1 ζ))
    omega
  exact ⟨n, hnt, by have := min_le_left (Lw1 ζ t) ((Finset.range (t + 1)).inf' ⟨0, by simp⟩ (Lw1 ζ)); omega⟩

/-- `N^L` is the first `n > t` with `L(n) < L(t)` (i.e. `L(n) ≤ L(t) - 1`). -/
theorem nlOf_spec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (t : ℕ) :
    t < nlOf ζ t ∧ Lw1 ζ (nlOf ζ t) < Lw1 ζ t ∧ ∀ i, t < i → i < nlOf ζ t → Lw1 ζ t ≤ Lw1 ζ i := by
  obtain ⟨j, hj, h1, h2, h3⟩ := descTime_spec ζ t (descTime_exists hL t)
  unfold nlOf
  rw [hj]
  exact ⟨h1, h2, h3⟩

theorem NLk_spec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    NRk ζ k < NLk ζ k ∧ Lw1 ζ (NLk ζ k) < Lw1 ζ (NRk ζ k) ∧
      ∀ i, NRk ζ k < i → i < NLk ζ k → Lw1 ζ (NRk ζ k) ≤ Lw1 ζ i :=
  nlOf_spec hL (NRk ζ k)

/-- The step at time `N^L` is a face step with `x ≥ 1`, so `R` does not decrease there. -/
theorem NLk_step {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ x y, x ≠ 0 ∧ ζ (NLk ζ k - 1) = Step.face x y := by
  obtain ⟨h1, h2, h3⟩ := NLk_spec hL k
  have hpos : 0 < NLk ζ k := by omega
  have hge : Lw1 ζ (NRk ζ k) ≤ Lw1 ζ (NLk ζ k - 1) := by
    rcases Nat.eq_or_lt_of_le (show NRk ζ k ≤ NLk ζ k - 1 by omega) with h | h
    · rw [h]
    · exact h3 _ h (by omega)
  apply Lw1_step_lt (n := NLk ζ k - 1)
  rw [show NLk ζ k - 1 + 1 = NLk ζ k by omega]
  omega

theorem Rw2_NLk_ge {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    Rw2 ζ (NLk ζ k - 1) ≤ Rw2 ζ (NLk ζ k) := by
  obtain ⟨x, y, -, hz⟩ := NLk_step hL k
  have hpos : 0 < NLk ζ k := (NLk_spec hL k).1.trans_le' (Nat.zero_le _)
  have := Rw2_succ ζ (NLk ζ k - 1)
  rw [show NLk ζ k - 1 + 1 = NLk ζ k by have := (NLk_spec hL k); omega, hz] at this
  simp only [Step.vec] at this
  omega

/-- **Finiteness and ordering of the stopping times (4.7).** -/
theorem NRk_spec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) :
    NLk ζ k < NRk ζ (k + 1) ∧ Rw2 ζ (NRk ζ (k + 1)) = Rw2 ζ (NLk ζ k - 1) - 1 ∧
      (∀ m, NLk ζ k + 1 ≤ m → m < NRk ζ (k + 1) → Rw2 ζ m ≠ Rw2 ζ (NLk ζ k - 1) - 1) := by
  have hlt : Rw2 ζ (NLk ζ k - 1) - 1 < Rw2 ζ (NLk ζ k) := by
    have := Rw2_NLk_ge hL k; omega
  obtain ⟨hm, hv, hmin⟩ := rHit_spec hR (a := NLk ζ k + 1) (c := Rw2 ζ (NLk ζ k - 1) - 1)
    (by have := Rw2_step_ge ζ (NLk ζ k); have := Rw2_NLk_ge hL k; omega)
  exact ⟨by rw [NRk_succ]; omega, by rw [NRk_succ]; exact hv, fun m h1 h2 => by
    rw [NRk_succ] at h2; exact hmin m h1 h2⟩

/-- Between `N^L_k` and `N^R_{k+1}` the walk `R` stays strictly above its target level. -/
theorem Rw2_gt_between {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : ∀ m, NLk ζ k ≤ m → m < NRk ζ (k + 1) → Rw2 ζ (NLk ζ k - 1) - 1 < Rw2 ζ m := by
  obtain ⟨h1, h2, h3⟩ := NRk_spec hL hR k
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; have := Rw2_NLk_ge hL k; omega
  | succ m hm ih =>
    intro hlt
    have a1 := ih (by omega)
    have a2 := Rw2_step_ge ζ m
    have a3 := h3 (m + 1) (by omega) hlt
    omega

/-- **Property 4, walk part ((4.8) and (4.10)).**  The step at time `N^R_{k+1}` is `(1, -1)`. -/
theorem NRk_step_east {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : ζ (NRk ζ (k + 1) - 1) = Step.east := by
  obtain ⟨h1, h2, h3⟩ := NRk_spec hL hR k
  apply Rw2_step_eq_east
  have a1 := Rw2_gt_between hL hR k (NRk ζ (k + 1) - 1) (by omega) (by omega)
  have a2 := Rw2_step_ge ζ (NRk ζ (k + 1) - 1)
  rw [show NRk ζ (k + 1) - 1 + 1 = NRk ζ (k + 1) by omega] at a2 ⊢
  omega

theorem NRk_lt_NLk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) : NRk ζ k < NLk ζ k :=
  (NLk_spec hL k).1

theorem NLk_lt_NRk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : NLk ζ k < NRk ζ (k + 1) :=
  (NRk_spec hL hR k).1

theorem NRk_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    StrictMono (NRk ζ) :=
  strictMono_nat_of_lt_succ fun k => (NRk_lt_NLk hL k).trans (NLk_lt_NRk hL hR k)

theorem le_NRk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    k ≤ NRk ζ k := (NRk_strictMono hL hR).id_le k

/-- The times `S_1`-block `k`: `N^R_k ≤ j ≤ N^L_k - 1` (4.11). -/
noncomputable def S1Block (ζ : ℕ → Step) (k : ℕ) : Set ℕ := Set.Ico (NRk ζ k) (NLk ζ k)

/-- The times `S_2`-block `k`: `N^L_k ≤ j ≤ N^R_{k+1} - 1` (4.12). -/
noncomputable def S2Block (ζ : ℕ → Step) (k : ℕ) : Set ℕ := Set.Ico (NLk ζ k) (NRk ζ (k + 1))

/-- The interleaved sequence `N^R_0 < N^L_0 < N^R_1 < N^L_1 < ⋯`. -/
noncomputable def tmSeq (ζ : ℕ → Step) (i : ℕ) : ℕ := if i % 2 = 0 then NRk ζ (i / 2) else NLk ζ (i / 2)

theorem tmSeq_even (ζ : ℕ → Step) (k : ℕ) : tmSeq ζ (2 * k) = NRk ζ k := by simp [tmSeq]

theorem tmSeq_odd (ζ : ℕ → Step) (k : ℕ) : tmSeq ζ (2 * k + 1) = NLk ζ k := by
  simp [tmSeq, Nat.add_mod, Nat.add_div]

theorem tmSeq_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    StrictMono (tmSeq ζ) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [tmSeq_even, show 2 * k + 1 = 2 * k + 1 from rfl, tmSeq_odd]; exact NRk_lt_NLk hL k
  · rw [tmSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tmSeq_even]; exact NLk_lt_NRk hL hR k

theorem tmSeq_zero (ζ : ℕ → Step) : tmSeq ζ 0 = 0 := by simp [tmSeq, NRk_zero]

/-- **Partition of times** (`S_1 ∪ S_2 = ℕ`, disjointly).  Every `j ≥ 0` lies in exactly one of the blocks
`[N^R_0, N^L_0), [N^L_0, N^R_1), [N^R_1, N^L_1), …`; the even blocks are the sets `S_1(k)` (`tmSeq_even`,
`tmSeq_odd`) and the odd blocks the sets `S_2(k)`. -/
theorem partition_times {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (j : ℕ) : ∃! i : ℕ, j ∈ Set.Ico (tmSeq ζ i) (tmSeq ζ (i + 1)) := by
  classical
  have hm := tmSeq_strictMono hL hR
  have hex : ∃ i, j < tmSeq ζ (i + 1) := ⟨j, by have := hm.id_le (j + 1); simp only [id] at this; omega⟩
  have hk : j < tmSeq ζ (Nat.find hex + 1) := Nat.find_spec hex
  have hk0 : tmSeq ζ (Nat.find hex) ≤ j := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, tmSeq_zero]; exact Nat.zero_le _
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
  refine ⟨Nat.find hex, ⟨hk0, hk⟩, fun i' ⟨h1, h2⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hm.monotone (show i' + 1 ≤ Nat.find hex by omega); omega
  · have := hm.monotone (show Nat.find hex + 1 ≤ i' by omega); omega

/-- **Deliverable 1 (finiteness, almost surely).**  Almost surely every `N^L_k`, `N^R_k` is finite, i.e. the
defining sets are non-empty: `L` and `R` are unbounded below (`ae_oscZ`), and the minimal times satisfy the
specifications `NLk_spec`, `NRk_spec`, `NRk_step_east` and the partition `partition_times`. -/
theorem ae_times_finite (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∀ c : ℤ, ∃ n, Lw1 (shiftSeq ξ 0) n ≤ c) ∧ (∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c) ∧
      ∀ k : ℕ, (NRk (shiftSeq ξ 0) k < NLk (shiftSeq ξ 0) k ∧
        Lw1 (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k) < Lw1 (shiftSeq ξ 0) (NRk (shiftSeq ξ 0) k) ∧
        ∀ i, NRk (shiftSeq ξ 0) k < i → i < NLk (shiftSeq ξ 0) k →
          Lw1 (shiftSeq ξ 0) (NRk (shiftSeq ξ 0) k) ≤ Lw1 (shiftSeq ξ 0) i) ∧
      (NLk (shiftSeq ξ 0) k < NRk (shiftSeq ξ 0) (k + 1) ∧
        Rw2 (shiftSeq ξ 0) (NRk (shiftSeq ξ 0) (k + 1)) =
          Rw2 (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k - 1) - 1 ∧
        ∀ m, NLk (shiftSeq ξ 0) k + 1 ≤ m → m < NRk (shiftSeq ξ 0) (k + 1) →
          Rw2 (shiftSeq ξ 0) m ≠ Rw2 (shiftSeq ξ 0) (NLk (shiftSeq ξ 0) k - 1) - 1) := by
  filter_upwards [ae_oscZ W] with ξ hO
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  exact ⟨hL, hR, fun k => ⟨NLk_spec hL k, NRk_spec hL hR k⟩⟩

end BipolarBusemann.Internal.Section4

end
