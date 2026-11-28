module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Zhat
public import BipolarBusemann.Infrastructure.Walk.IIDShift

/-!
# The law of `Ẑ` (packet B4): shift behaviour of the times (4.7)

For a sequence `ζ` with `L` and `R` unbounded below (`ZlGoodSeq ζ`) and a block start `s = NRk ζ j`, the sequence
`ζ'' = shiftN s ζ` again is good and its times are the shifted times of `ζ`:
`NRk ζ (j + k) = s + NRk ζ'' k`, `NLk ζ (j + k) = s + NLk ζ'' k` (`ZlNRk_add_shift`, `ZlNLk_add_shift`).
Consequently (`zl_idxSet_shift`) the index set of `Ẑ` splits as
`[0, a) ∪ {b} ∪ (b + 1 + IdxSet ζ'')` with `a = NL_0 - 1`, `b = NR_1 - 1`, and the walk `Ẑ` obeys the recursion
`Ẑ ζ = ζ|[0,a) ++ [east] ++ Ẑ (shiftN (NR_1) ζ)` (`zl_zhat_lt`, `zl_zhat_eq`, `zl_zhat_add`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant

/-- `L` and `R` are unbounded below. -/
def ZlGoodSeq (ζ : ℕ → Step) : Prop :=
  (∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) ∧ (∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)

theorem ZlZwalkN_shiftN (s j : ℕ) (ζ : ℕ → Step) :
    ZwalkN (shiftN s ζ) j = ZwalkN ζ (s + j) - ZwalkN ζ s := by
  unfold ZwalkN
  rw [Finset.sum_range_add]
  simp [shiftN]

theorem ZlLw1_shiftN (s j : ℕ) (ζ : ℕ → Step) : Lw1 (shiftN s ζ) j = Lw1 ζ (s + j) - Lw1 ζ s := by
  simp [Lw1, ZlZwalkN_shiftN]

theorem ZlRw2_shiftN (s j : ℕ) (ζ : ℕ → Step) : Rw2 (shiftN s ζ) j = Rw2 ζ (s + j) - Rw2 ζ s := by
  simp [Rw2, ZlZwalkN_shiftN]

theorem zl_exists_ge_le {f : ℕ → ℤ} (hf : ∀ c : ℤ, ∃ n, f n ≤ c) (s : ℕ) (c : ℤ) :
    ∃ n, s ≤ n ∧ f n ≤ c := by
  obtain ⟨n, hn⟩ := hf (min c ((Finset.range (s + 1)).inf' ⟨0, by simp⟩ f) - 1)
  have h1 := min_le_left c ((Finset.range (s + 1)).inf' ⟨0, by simp⟩ f)
  have h2 := min_le_right c ((Finset.range (s + 1)).inf' ⟨0, by simp⟩ f)
  refine ⟨n, ?_, by omega⟩
  by_contra hlt
  push Not at hlt
  have : (Finset.range (s + 1)).inf' ⟨0, by simp⟩ f ≤ f n := Finset.inf'_le _ (by simp; omega)
  omega

theorem zl_hL_shift {ζ : ℕ → Step} (h : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (s : ℕ) :
    ∀ c : ℤ, ∃ n, Lw1 (shiftN s ζ) n ≤ c := by
  intro c
  obtain ⟨n, hn, hn'⟩ := zl_exists_ge_le h s (c + Lw1 ζ s)
  refine ⟨n - s, ?_⟩
  rw [ZlLw1_shiftN, show s + (n - s) = n by omega]
  omega

theorem zl_hR_shift {ζ : ℕ → Step} (h : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (s : ℕ) :
    ∀ c : ℤ, ∃ n, Rw2 (shiftN s ζ) n ≤ c := by
  intro c
  obtain ⟨n, hn, hn'⟩ := zl_exists_ge_le h s (c + Rw2 ζ s)
  refine ⟨n - s, ?_⟩
  rw [ZlRw2_shiftN, show s + (n - s) = n by omega]
  omega

theorem ZlGoodSeq.shift {ζ : ℕ → Step} (h : ZlGoodSeq ζ) (s : ℕ) : ZlGoodSeq (shiftN s ζ) :=
  ⟨zl_hL_shift h.1 s, zl_hR_shift h.2 s⟩

/-- `N^L` commutes with shifts. -/
theorem zl_nlOf_shift {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (s t : ℕ) :
    nlOf ζ (s + t) = s + nlOf (shiftN s ζ) t := by
  obtain ⟨h1, h2, h3⟩ := nlOf_spec hL (s + t)
  obtain ⟨g1, g2, g3⟩ := nlOf_spec (zl_hL_shift hL s) t
  simp only [ZlLw1_shiftN] at g2 g3
  rcases lt_trichotomy (nlOf ζ (s + t)) (s + nlOf (shiftN s ζ) t) with h | h | h
  · exfalso
    have := g3 (nlOf ζ (s + t) - s) (by omega) (by omega)
    rw [show s + (nlOf ζ (s + t) - s) = nlOf ζ (s + t) by omega] at this
    omega
  · exact h
  · exfalso
    have := h3 (s + nlOf (shiftN s ζ) t) (by omega) h
    omega

/-- `rHit` commutes with shifts. -/
theorem zl_rHit_shift {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (s a : ℕ) (c : ℤ)
    (h : c ≤ Rw2 ζ (s + a)) :
    rHit ζ (s + a) c = s + rHit (shiftN s ζ) a (c - Rw2 ζ s) := by
  obtain ⟨a1, a2, a3⟩ := rHit_spec hR h
  obtain ⟨b1, b2, b3⟩ := rHit_spec (zl_hR_shift hR s) (a := a) (c := c - Rw2 ζ s)
    (by rw [ZlRw2_shiftN]; omega)
  rw [ZlRw2_shiftN] at b2
  rcases lt_trichotomy (rHit ζ (s + a) c) (s + rHit (shiftN s ζ) a (c - Rw2 ζ s)) with h' | h' | h'
  · exfalso
    refine b3 (rHit ζ (s + a) c - s) (by omega) (by omega) ?_
    rw [ZlRw2_shiftN, show s + (rHit ζ (s + a) c - s) = rHit ζ (s + a) c by omega, a2]
  · exact h'
  · exfalso
    exact a3 (s + rHit (shiftN s ζ) a (c - Rw2 ζ s)) (by omega) h' (by omega)

/-- **Shift of the times (4.7).** -/
theorem ZlNRk_NLk_add_shift {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (j k : ℕ) :
    NRk ζ (j + k) = NRk ζ j + NRk (shiftN (NRk ζ j) ζ) k ∧
      NLk ζ (j + k) = NRk ζ j + NLk (shiftN (NRk ζ j) ζ) k := by
  set s := NRk ζ j with hs
  have hG'' := hG.shift s
  induction k with
  | zero =>
    refine ⟨by simp [NRk_zero, hs], ?_⟩
    have := zl_nlOf_shift hG.1 s 0
    simp only [Nat.add_zero] at this
    simp only [NLk, Nat.add_zero, NRk_zero]
    exact this
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpos : 0 < NLk (shiftN s ζ) k := (NLk_spec hG''.1 k).1.trans_le' (Nat.zero_le _)
    have e1 : NRk ζ (j + (k + 1)) = s + NRk (shiftN s ζ) (k + 1) := by
      rw [← Nat.add_assoc, NRk_succ, ih2, NRk_succ]
      have hA : Rw2 (shiftN s ζ) (NLk (shiftN s ζ) k - 1) - 1 ≤
          Rw2 (shiftN s ζ) (NLk (shiftN s ζ) k + 1) := by
        have := Rw2_NLk_ge hG''.1 k
        have := Rw2_step_ge (shiftN s ζ) (NLk (shiftN s ζ) k)
        omega
      rw [ZlRw2_shiftN, ZlRw2_shiftN] at hA
      rw [show s + NLk (shiftN s ζ) k + 1 = s + (NLk (shiftN s ζ) k + 1) by ring,
        show s + NLk (shiftN s ζ) k - 1 = s + (NLk (shiftN s ζ) k - 1) by omega]
      rw [zl_rHit_shift hG.2 s _ _ (by omega)]
      congr 2
      rw [ZlRw2_shiftN]
      omega
    refine ⟨e1, ?_⟩
    show nlOf ζ (NRk ζ (j + (k + 1))) = _
    rw [e1, zl_nlOf_shift hG.1]
    rfl

theorem ZlNRk_add_shift {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (j k : ℕ) :
    NRk ζ (j + k) = NRk ζ j + NRk (shiftN (NRk ζ j) ζ) k := (ZlNRk_NLk_add_shift hG j k).1

theorem ZlNLk_add_shift {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (j k : ℕ) :
    NLk ζ (j + k) = NRk ζ j + NLk (shiftN (NRk ζ j) ζ) k := (ZlNRk_NLk_add_shift hG j k).2

end BipolarBusemann.Internal.Section4

end
