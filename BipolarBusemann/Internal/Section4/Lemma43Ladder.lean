module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43West
public import BipolarBusemann.Frozen.Infinite.ladderT
public import BipolarBusemann.Frozen.Infinite.xWest

/-!
# Lemma 4.3 (packet B1): ladder times and the west boundary dictionary

For `ζ` with `L = (ZwalkN ζ ·).1` unbounded below, all strict descending ladder times `T_k = ladderT ζ k`
exist, `L(T_k)` is the running minimum, and the values taken by the lower-left length `|LL n|` are exactly
the heights `H_k = |LL (T_k)|`, enumerated in increasing order (`Nat.count`).  Hence
`xWest ζ k = westVtx ζ H_k`, which is the tail of `λ_{T_k}`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The first coordinate of the one-sided walk. -/
abbrev Lw1 (ζ : ℕ → Step) (n : ℕ) : ℤ := (ZwalkN ζ n).1

theorem descTime_spec (ζ : ℕ → Step) (t : ℕ) (h : ∃ j, t < j ∧ Lw1 ζ j < Lw1 ζ t) :
    ∃ j, descTime ζ t = some j ∧ t < j ∧ Lw1 ζ j < Lw1 ζ t ∧
      ∀ i, t < i → i < j → Lw1 ζ t ≤ Lw1 ζ i := by
  classical
  unfold descTime
  rw [dif_pos h]
  refine ⟨Nat.find h, rfl, (Nat.find_spec h).1, (Nat.find_spec h).2, fun i hti hij => ?_⟩
  by_contra hc
  exact Nat.find_min h hij ⟨hti, not_le.mp hc⟩

theorem ladder_succ {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k T : ℕ}
    (hT : ladderT ζ k = some T) (hmin : ∀ i ≤ T, Lw1 ζ T ≤ Lw1 ζ i) :
    ∃ T', ladderT ζ (k + 1) = some T' ∧ T < T' ∧ Lw1 ζ T' < Lw1 ζ T ∧
      ∀ i, T < i → i < T' → Lw1 ζ T ≤ Lw1 ζ i := by
  have hex : ∃ j, T < j ∧ Lw1 ζ j < Lw1 ζ T := by
    obtain ⟨n, hn⟩ := hL (Lw1 ζ T - 1)
    refine ⟨n, ?_, by omega⟩
    by_contra hc
    have := hmin n (by omega)
    omega
  obtain ⟨j, hj, h1, h2, h3⟩ := descTime_spec ζ T hex
  exact ⟨j, by simp [ladderT, hT, hj], h1, h2, h3⟩

/-- All ladder times exist, `L` has a weak minimum at each, strict for `k ≥ 1`. -/
theorem ladder_exists {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ T, ladderT ζ k = some T ∧ (∀ i ≤ T, Lw1 ζ T ≤ Lw1 ζ i) ∧ (0 < k → ∀ i < T, Lw1 ζ T < Lw1 ζ i) := by
  induction k with
  | zero =>
    refine ⟨0, rfl, fun i hi => ?_, by omega⟩
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    obtain ⟨T, hT, hmin, -⟩ := ih
    obtain ⟨T', hT', h1, h2, h3⟩ := ladder_succ hL hT hmin
    refine ⟨T', hT', fun i hi => ?_, fun _ i hi => ?_⟩
    · rcases lt_trichotomy i T with h | h | h
      · have := hmin i (by omega); omega
      · subst h; omega
      · rcases Nat.lt_or_ge i T' with h' | h'
        · have := h3 i h h'; omega
        · have : i = T' := by omega
          subst this; exact le_rfl
    · rcases lt_trichotomy i T with h | h | h
      · have := hmin i (by omega); omega
      · subst h; omega
      · have := h3 i h hi; omega

/-- The `k`-th ladder time (`0` when it does not exist). -/
noncomputable def Tk (ζ : ℕ → Step) (k : ℕ) : ℕ := (ladderT ζ k).getD 0

theorem ladderT_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ladderT ζ k = some (Tk ζ k) := by
  obtain ⟨T, hT, -⟩ := ladder_exists hL k
  simp [Tk, hT]

theorem Tk_zero (ζ : ℕ → Step) : Tk ζ 0 = 0 := rfl

theorem Tk_weak {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∀ i ≤ Tk ζ k, Lw1 ζ (Tk ζ k) ≤ Lw1 ζ i := by
  obtain ⟨T, hT, h, -⟩ := ladder_exists hL k
  have : Tk ζ k = T := by simp [Tk, hT]
  rw [this]; exact h

theorem Tk_strict {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k : ℕ} (hk : 0 < k) :
    ∀ i < Tk ζ k, Lw1 ζ (Tk ζ k) < Lw1 ζ i := by
  obtain ⟨T, hT, -, h⟩ := ladder_exists hL k
  have : Tk ζ k = T := by simp [Tk, hT]
  rw [this]; exact h hk

theorem Tk_succ {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    Tk ζ k < Tk ζ (k + 1) ∧ Lw1 ζ (Tk ζ (k + 1)) < Lw1 ζ (Tk ζ k) ∧
      ∀ i, Tk ζ k < i → i < Tk ζ (k + 1) → Lw1 ζ (Tk ζ k) ≤ Lw1 ζ i := by
  obtain ⟨T', hT', h1, h2, h3⟩ := ladder_succ hL (ladderT_eq hL k) (Tk_weak hL k)
  have : Tk ζ (k + 1) = T' := by simp [Tk, hT']
  rw [this]; exact ⟨h1, h2, h3⟩

theorem Tk_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : StrictMono (Tk ζ) :=
  strictMono_nat_of_lt_succ fun k => (Tk_succ hL k).1

theorem le_Tk (ζ : ℕ → Step) (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) : k ≤ Tk ζ k :=
  (Tk_strictMono hL).id_le k

/-- `|LL n| = -min_{j ≤ n} L j`. -/
theorem LLn_eq (ζ : ℕ → Step) (n : ℕ) :
    (LLn ζ n : ℤ) = - walkMin (Lw1 ζ) n := (lengths_stageN ζ n).1

theorem walkMin_eq_of {f : ℕ → ℤ} {n j : ℕ} (hj : j ≤ n) (h : ∀ i ≤ n, f j ≤ f i) :
    walkMin f n = f j := by
  unfold walkMin
  apply le_antisymm
  · exact Finset.inf'_le f (by simp; omega)
  · exact Finset.le_inf' _ _ (fun i hi => h i (by simp at hi; omega))

theorem LLn_Tk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    (LLn ζ (Tk ζ k) : ℤ) = - Lw1 ζ (Tk ζ k) := by
  rw [LLn_eq, walkMin_eq_of le_rfl (Tk_weak hL k)]

theorem LLn_Tk_lt {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    LLn ζ (Tk ζ k) < LLn ζ (Tk ζ (k + 1)) := by
  have h1 := LLn_Tk hL k
  have h2 := LLn_Tk hL (k + 1)
  have := (Tk_succ hL k).2.1
  omega

theorem LLn_Tk_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) :
    StrictMono (fun k => LLn ζ (Tk ζ k)) :=
  strictMono_nat_of_lt_succ fun k => LLn_Tk_lt hL k

/-- Every value of `|LL n|` is some height `|LL (T_k)|`. -/
theorem LLn_mem {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ) :
    ∃ k, LLn ζ n = LLn ζ (Tk ζ k) := by
  classical
  have hex : ∃ k, n < Tk ζ k := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_Tk ζ hL (n + 1))⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, Tk_zero] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 : n < Tk ζ (k + 1) := by rw [← hk]; exact Nat.find_spec hex
  have h2 : Tk ζ k ≤ n := by
    by_contra hc
    exact Nat.find_min hex (show k < Nat.find hex by omega) (by omega)
  refine ⟨k, ?_⟩
  have hw : walkMin (Lw1 ζ) n = Lw1 ζ (Tk ζ k) := by
    apply walkMin_eq_of h2
    intro i hi
    rcases Nat.lt_or_ge (Tk ζ k) i with h | h
    · exact (Tk_succ hL k).2.2 i h (by omega)
    · exact Tk_weak hL k i h
  have := LLn_eq ζ n
  have h3 := LLn_Tk hL k
  omega

theorem WestOut_iff_range {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (t : ℕ) :
    WestOut ζ t ↔ ∃ n, LLn ζ n = t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    refine ⟨fun _ => ⟨0, LLn_zero ζ⟩, fun _ => ⟨_, ?_, ⟨0, rfl⟩⟩⟩
    simp [westVtx]
  · obtain ⟨n, hn⟩ := hL (-(t : ℤ))
    have hN : t ≤ LLn ζ n := by
      have h1 := LLn_eq ζ n
      have h2 : walkMin (Lw1 ζ) n ≤ Lw1 ζ n := Finset.inf'_le _ (by simp)
      omega
    exact westOut_iff ζ hpos hN

theorem count_WestOut {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) [DecidablePred (WestOut ζ)]
    (k : ℕ) : WestOut ζ (LLn ζ (Tk ζ k)) ∧ Nat.count (WestOut ζ) (LLn ζ (Tk ζ k)) = k := by
  refine ⟨(WestOut_iff_range hL _).mpr ⟨_, rfl⟩, ?_⟩
  induction k with
  | zero => simp [Tk_zero, LLn_zero]
  | succ k ih =>
    have hlt := LLn_Tk_lt hL k
    obtain ⟨d, hd⟩ : ∃ d, LLn ζ (Tk ζ (k + 1)) = LLn ζ (Tk ζ k) + d := ⟨_, (Nat.add_sub_of_le hlt.le).symm⟩
    rw [hd, Nat.count_add, ih]
    have hcnt : Nat.count (fun i => WestOut ζ (LLn ζ (Tk ζ k) + i)) d = 1 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hw⟩
        by_contra hne
        obtain ⟨n, hn⟩ := (WestOut_iff_range hL _).mp hw
        obtain ⟨j, hj⟩ := LLn_mem hL n
        have hmono := LLn_Tk_strictMono hL
        rcases Nat.lt_or_ge k j with h | h
        · have := hmono.monotone (show k + 1 ≤ j from h)
          omega
        · have := hmono.monotone h
          omega
      · rintro rfl
        exact ⟨by omega, by simpa using (WestOut_iff_range hL _).mpr ⟨_, rfl⟩⟩
    rw [hcnt]

/-- `x_{-k}` is the west vertex of index `H_k`. -/
theorem xWest_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    xWest ζ k = westVtx ζ (LLn ζ (Tk ζ k)) := by
  classical
  unfold xWest
  have hex : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = k :=
    ⟨_, count_WestOut hL k⟩
  rw [dif_pos hex]
  have := hex.choose_spec
  have h2 := count_WestOut hL (ζ := ζ) k
  have : hex.choose = LLn ζ (Tk ζ k) :=
    Nat.count_injective (p := WestOut ζ) this.1 h2.1 (this.2.trans h2.2.symm)
  rw [this]

end BipolarBusemann.Internal.Section4

end
