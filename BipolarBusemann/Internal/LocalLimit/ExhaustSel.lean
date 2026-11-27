/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Choosing the times of the exhaustion argument (packet LL-B3b)

For integer sequences `L`, `R : ℤ → ℤ` with `inf = -∞` along `n → ∞` and `n → -∞` for both, and any time
`t`, `exists_times` produces `a₀ < t < i < j` satisfying (H1)-(H4) of `vertexExh_of_times`:
`a₀` is the last argmin of `R` on a long window `[-N, t]`, `i` is the first time after `t` with
`R i ≤ R a₀`, and `j` is the first time after `i` with `L j < min_{[a₀,i]} L`.
-/

@[expose] public section

namespace BipolarBusemann

namespace Internal.LocalLimit.Exhaust

/-- An unbounded-below sequence goes below `x` after any prescribed index. -/
theorem exists_ge_of_unbounded {f : ℕ → ℤ} (h : ∀ x : ℤ, ∃ n : ℕ, f n ≤ x) (x : ℤ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ f n ≤ x := by
  induction N generalizing x with
  | zero => obtain ⟨n, hn⟩ := h x; exact ⟨n, Nat.zero_le _, hn⟩
  | succ N ih =>
    obtain ⟨n, hn, hfn⟩ := ih (min x (f N - 1))
    have h1 : f n ≤ x := le_trans hfn (min_le_left _ _)
    have h2 : f n ≤ f N - 1 := le_trans hfn (min_le_right _ _)
    refine ⟨n, ?_, h1⟩
    rcases Nat.eq_or_lt_of_le hn with h3 | h3
    · subst h3; omega
    · exact h3

theorem exists_times (L R : ℤ → ℤ)
    (hLn : ∀ x : ℤ, ∃ n : ℕ, L (-(n : ℤ)) ≤ x) (hRn : ∀ x : ℤ, ∃ n : ℕ, R (-(n : ℤ)) ≤ x)
    (hLp : ∀ x : ℤ, ∃ n : ℕ, L (n : ℤ) ≤ x) (hRp : ∀ x : ℤ, ∃ n : ℕ, R (n : ℤ) ≤ x) (t : ℤ) :
    ∃ a₀ i j : ℤ, a₀ < t ∧ t < i ∧ i < j ∧
      (∀ u, a₀ < u → u ≤ t → R a₀ < R u) ∧
      (∃ s, a₀ ≤ s ∧ s < t ∧ L s < L t) ∧
      (∀ u, a₀ ≤ u → u ≤ i → R i ≤ R u) ∧
      (∀ u, a₀ ≤ u → u < j → L j < L u) := by
  classical
  -- a time `s0 < t` with `L s0 < L t`
  obtain ⟨n0, hn0, hL0⟩ := exists_ge_of_unbounded (f := fun n => L (-(n : ℤ))) hLn (L t - 1)
    (1 - t).toNat
  have hs0t : -(n0 : ℤ) < t := by omega
  set s0 : ℤ := -(n0 : ℤ) with hs0
  -- a long window
  have hne0 : (Finset.Icc s0 t).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  set m := (Finset.Icc s0 t).inf' hne0 R with hm
  obtain ⟨N, hN, hRN⟩ := exists_ge_of_unbounded (f := fun n => R (-(n : ℤ))) hRn (m - 1) n0
  have hNs0 : -(N : ℤ) ≤ s0 := by omega
  have hS : (Finset.Icc (-(N : ℤ)) t).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  set mm := (Finset.Icc (-(N : ℤ)) t).inf' hS R with hmm
  obtain ⟨u0, hu0, hu0e⟩ := Finset.exists_mem_eq_inf' hS R
  have hA : ((Finset.Icc (-(N : ℤ)) t).filter (fun u => R u = mm)).Nonempty :=
    ⟨u0, Finset.mem_filter.2 ⟨hu0, hu0e.symm⟩⟩
  set a₀ := ((Finset.Icc (-(N : ℤ)) t).filter (fun u => R u = mm)).max' hA with ha₀
  have ha₀mem := Finset.max'_mem _ hA
  rw [← ha₀] at ha₀mem
  obtain ⟨ha₀S, ha₀R⟩ := Finset.mem_filter.1 ha₀mem
  have ha₀S' := Finset.mem_Icc.1 ha₀S
  have hmm_le : ∀ u, -(N : ℤ) ≤ u → u ≤ t → mm ≤ R u := fun u h1 h2 =>
    Finset.inf'_le R (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hmm_N : mm ≤ m - 1 := le_trans (hmm_le (-(N : ℤ)) le_rfl (by omega)) hRN
  have hm_le : ∀ u, s0 ≤ u → u ≤ t → m ≤ R u := fun u h1 h2 =>
    Finset.inf'_le R (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have ha₀s0 : a₀ < s0 := by
    by_contra hcon
    have := hm_le a₀ (by omega) ha₀S'.2
    omega
  have H1 : ∀ u, a₀ < u → u ≤ t → R a₀ < R u := by
    intro u h1 h2
    have h3 := hmm_le u (by omega) h2
    rcases eq_or_lt_of_le h3 with h4 | h4
    · exfalso
      have : u ∈ (Finset.Icc (-(N : ℤ)) t).filter (fun u => R u = mm) :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, h4.symm⟩
      have := Finset.le_max' _ u this
      rw [← ha₀] at this
      omega
    · omega
  -- the time `i`
  obtain ⟨n2, hn2⟩ := hRp (mm - 1)
  have hn2t : t < (n2 : ℤ) := by
    by_contra hcon
    have := hmm_le (n2 : ℤ) (by omega) (by omega)
    omega
  have hexi : ∃ k : ℕ, R (t + 1 + k) ≤ R a₀ := ⟨(n2 - t - 1).toNat, by
    have : t + 1 + (((n2 - t - 1).toNat : ℕ) : ℤ) = n2 := by omega
    rw [this]; omega⟩
  set k0 := Nat.find hexi with hk0
  have hk0spec : R (t + 1 + k0) ≤ R a₀ := Nat.find_spec hexi
  have hk0min : ∀ k, k < k0 → R a₀ < R (t + 1 + k) := fun k hk => by
    have := Nat.find_min hexi hk
    omega
  set i : ℤ := t + 1 + k0 with hi
  have hti : t < i := by omega
  have H3 : ∀ u, a₀ ≤ u → u ≤ i → R i ≤ R u := by
    intro u h1 h2
    by_cases hut : u ≤ t
    · have := hmm_le u (by omega) hut
      omega
    · rcases eq_or_lt_of_le h2 with h3 | h3
      · rw [h3]
      · have := hk0min (u - t - 1).toNat (by omega)
        have e : t + 1 + (((u - t - 1).toNat : ℕ) : ℤ) = u := by omega
        rw [e] at this
        omega
  -- the time `j`
  have hne3 : (Finset.Icc a₀ i).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hne4 : (Finset.Icc (-(N : ℤ)) i).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  set m3 := (Finset.Icc a₀ i).inf' hne3 L with hm3
  set m4 := (Finset.Icc (-(N : ℤ)) i).inf' hne4 L with hm4
  have hm43 : m4 ≤ m3 :=
    Finset.inf'_mono L (Finset.Icc_subset_Icc ha₀S'.1 le_rfl) hne3
  obtain ⟨n3, hn3⟩ := hLp (m4 - 1)
  have hn3i : i < (n3 : ℤ) := by
    by_contra hcon
    have := Finset.inf'_le L (s := Finset.Icc (-(N : ℤ)) i) (b := (n3 : ℤ))
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    omega
  have hexj : ∃ k : ℕ, L (i + 1 + k) < m3 := ⟨(n3 - i - 1).toNat, by
    have : i + 1 + (((n3 - i - 1).toNat : ℕ) : ℤ) = n3 := by omega
    rw [this]; omega⟩
  set k1 := Nat.find hexj with hk1
  have hk1spec : L (i + 1 + k1) < m3 := Nat.find_spec hexj
  have hk1min : ∀ k, k < k1 → m3 ≤ L (i + 1 + k) := fun k hk => by
    have := Nat.find_min hexj hk
    omega
  set j : ℤ := i + 1 + k1 with hj
  have hij : i < j := by omega
  have H4 : ∀ u, a₀ ≤ u → u < j → L j < L u := by
    intro u h1 h2
    by_cases hui : u ≤ i
    · have := Finset.inf'_le L (s := Finset.Icc a₀ i) (b := u) (Finset.mem_Icc.2 ⟨h1, hui⟩)
      omega
    · have := hk1min (u - i - 1).toNat (by omega)
      have e : i + 1 + (((u - i - 1).toNat : ℕ) : ℤ) = u := by omega
      rw [e] at this
      omega
  refine ⟨a₀, i, j, by omega, hti, hij, H1, ⟨s0, by omega, hs0t, by omega⟩, H3, H4⟩

end Internal.LocalLimit.Exhaust

end BipolarBusemann

end
