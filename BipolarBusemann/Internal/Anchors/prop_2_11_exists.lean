/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Internal.LocalLimit.Assembly
public import BipolarBusemann.Internal.LocalLimit.AssemblyTransfer

/-!
# Provider for `BipolarBusemann.prop_2_11_exists`

Implementation module for the frozen anchor `BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`.

Take a supported `PathNums` (`exists_pathNums`), `ℓ = r = m + 1`, `n_k = m + k d + 1` and `α` in the
window `(1/2 + 1/(2+η), 1)`.  By `lawZ_coneEvent`, `W.lawZ (coneEvent n_k ℓ r)` is
`W.lawN (pathEvent (1, r) (m + k d) (ℓ, 1))`, which is bounded below by `lemmaA1_A5`
(Lemma A.1, (A.5)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace BipolarBusemann.Internal

open BipolarBusemann BipolarBusemann.Internal.LocalLimit

/-- Proposition 2.11, first statement: the provider of the frozen anchor. -/
theorem prop_2_11_exists (W : Weights) :
    ∃ ℓ r : ℕ, 1 ≤ ℓ ∧ 1 ≤ r ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
          W.lawZ (coneEvent (n k) ℓ r) := by
  obtain ⟨P, hP⟩ := PathNums.exists_pathNums W
  have hη := W.η_pos
  have h2η : 0 < 1 / (2 + W.η) := by positivity
  have hlt : 1 / (2 + W.η) < 1 / 2 := by
    rw [one_div_lt_one_div (by linarith) (by norm_num)]; linarith
  set α : ℝ := (1 / 2 + 1 / (2 + W.η) + 1) / 2 with hα
  have hα1 : 1 / 2 + 1 / (2 + W.η) < α := by rw [hα]; linarith
  have hα2 : α < 1 := by rw [hα]; linarith
  obtain ⟨γ, hγ⟩ := exists_middleWindow hη hα1 hα2
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := lemmaA1_A5 W P hP hγ
  have hd := P.d_pos
  refine ⟨P.ell, P.r, by simp [PathNums.ell], by simp [PathNums.r],
    fun k => P.m + k * P.d + 1, ?_, fun k => Nat.succ_le_succ (Nat.zero_le _), c₁, c₂, α, hc₁, hc₂,
    ⟨hγ.alpha_pos, hα2⟩, fun k => ?_⟩
  · intro a b hab
    have : a * P.d < b * P.d := Nat.mul_lt_mul_of_pos_right hab hd
    simp only
    omega
  · rw [lawZ_coneEvent W _ _ _ (Nat.succ_le_succ (Nat.zero_le _))]
    have e : P.m + k * P.d + 1 - 1 = P.m + k * P.d := by omega
    rw [e]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hbound k)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₁.le
    have h1 : (((P.m + k * P.d : ℕ)) : ℝ) ≤ ((P.m + k * P.d + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hγ.alpha_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 hc₂.le
    linarith

end BipolarBusemann.Internal

end

end
