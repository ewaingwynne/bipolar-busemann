/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Scheffé's lemma for mass functions on a countable type

If probability mass functions `f i` on a type `β` converge pointwise (along a filter) to a
probability mass function `g`, then `∑' b, |f i b - g b| → 0`: pointwise convergence implies
convergence in `ℓ¹` (total variation).  The proof is dominated convergence for sums (Tannery's
theorem) applied to the positive part `max (g - f i) 0`, using `∑ (f i - g) = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace BipolarBusemann.Infrastructure.Scheffe

/-- **Scheffé's lemma** for mass functions: pointwise convergence of probability mass functions
`f i → g` (along any filter) implies `ℓ¹` convergence. -/
theorem tendsto_tsum_abs_sub {ι β : Type*} {l : Filter ι} (f : ι → β → ℝ) (g : β → ℝ)
    (hf0 : ∀ᶠ i in l, ∀ b, 0 ≤ f i b) (hg0 : ∀ b, 0 ≤ g b) (hfs : ∀ᶠ i in l, HasSum (f i) 1)
    (hgs : HasSum g 1) (hlim : ∀ b, Tendsto (fun i => f i b) l (𝓝 (g b))) :
    Tendsto (fun i => ∑' b, |f i b - g b|) l (𝓝 0) := by
  have hsum_h : Tendsto (fun i => ∑' b, max (g b - f i b) 0) l (𝓝 (∑' _ : β, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := g) hgs.summable ?_ ?_
    · intro b
      have : Tendsto (fun i => max (g b - f i b) 0) l (𝓝 (max (g b - g b) 0)) :=
        ((tendsto_const_nhds.sub (hlim b)).max tendsto_const_nhds)
      simpa using this
    · filter_upwards [hf0] with i hi b
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hi b]) (hg0 b)
  have hzero : (∑' _ : β, (0 : ℝ)) = 0 := tsum_zero
  rw [hzero] at hsum_h
  have key : ∀ᶠ i in l, ∑' b, |f i b - g b| = 2 * ∑' b, max (g b - f i b) 0 := by
    filter_upwards [hf0, hfs] with i hi hfi
    have hpos : Summable fun b => max (g b - f i b) 0 :=
      Summable.of_nonneg_of_le (fun b => le_max_right _ _)
        (fun b => max_le (by linarith [hi b]) (hg0 b)) hgs.summable
    have hdiff : HasSum (fun b => f i b - g b) 0 := by
      simpa using hfi.sub hgs
    have h2 : HasSum (fun b => |f i b - g b|) (0 + 2 * ∑' b, max (g b - f i b) 0) := by
      have := hdiff.add (hpos.hasSum.mul_left 2)
      refine this.congr_fun ?_
      intro b
      by_cases hb : f i b ≤ g b
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
    rw [h2.tsum_eq, zero_add]
  have : Tendsto (fun i => 2 * ∑' b, max (g b - f i b) 0) l (𝓝 (2 * 0)) :=
    hsum_h.const_mul 2
  rw [mul_zero] at this
  exact this.congr' (key.mono fun i hi => hi.symm)

end BipolarBusemann.Infrastructure.Scheffe
