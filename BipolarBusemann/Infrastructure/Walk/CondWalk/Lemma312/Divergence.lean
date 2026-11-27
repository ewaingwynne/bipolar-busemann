/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Reduction
public import Mathlib.Analysis.PSeries

/-!
# TB1: condition (G) implies `∑ₙ P̂₀(Aₙ ∩ Bₙ) = ∞`

`Gset K k` is the event that `R` first reaches `-k` at a time `n` (so `A_n` holds) with
`L_n ≤ K k`.  If `P̂₀(Gset K k) ≥ p > 0` for all `k ≥ k₀`, then
`∑ₙ P̂₀(Aₙ ∩ Bₙ) = ∞` (`tsum_Phat_zero_A_inter_B_eq_top`), because
`∑ₙ 1{Aₙ}/U(L̂ₙ) ≥ ∑ₖ 1{G_k}/(K k + 1)` pathwise (the map `k ↦ n_k` is injective) and the harmonic
series diverges.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- `G_k`: `R` first reaches `-k` at a time `n` (`A_n`) with `L_n ≤ K k`. -/
def Gset (lstep rstep : α → ℤ) (K : ℝ) (k : ℕ) : Set (ℕ → α) :=
  {ω | ∃ n, ω ∈ Aset rstep n ∧ Lsum rstep n ω = -(k : ℤ) ∧ (Lsum lstep n ω : ℝ) ≤ K * k}

theorem measurableSet_Gset (lstep rstep : α → ℤ) (K : ℝ) (k : ℕ) :
    MeasurableSet (Gset lstep rstep K k) := by
  have : Gset lstep rstep K k = ⋃ n, Aset rstep n ∩ ({ω | Lsum rstep n ω = -(k : ℤ)} ∩
      {ω | (Lsum lstep n ω : ℝ) ≤ K * k}) := by
    ext ω; simp [Gset]
  rw [this]
  refine MeasurableSet.iUnion fun n => (measurableSet_Aset rstep n).inter ?_
  refine (measurableSet_eq_fun (measurable_Lsum rstep n) measurable_const).inter ?_
  exact measurableSet_le (measurable_from_top.comp (measurable_Lsum lstep n)) measurable_const

section
variable {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q]
  [SkipFreeStepLaw (q.map lstep)]

/-- The pathwise comparison. -/
theorem tsum_G_le_tsum_A {K : ℝ} (hK : 0 ≤ K) (ω : ℕ → α) :
    ∑' k : ℕ, (Gset lstep rstep K k).indicator
        (fun _ => ENNReal.ofReal (1 / (K * k + 1))) ω ≤
      ∑' n : ℕ, (Aset rstep n).indicator
        (fun ω => ENNReal.ofReal (1 / renewalU (q.map lstep) (level lstep 0 n ω))) ω := by
  classical
  set S : Set ℕ := {k | ω ∈ Gset lstep rstep K k} with hS
  have hind : ∀ k : ℕ, (Gset lstep rstep K k).indicator
      (fun _ => ENNReal.ofReal (1 / (K * k + 1))) ω =
      S.indicator (fun k : ℕ => ENNReal.ofReal (1 / (K * k + 1))) k := by
    intro k
    by_cases h : ω ∈ Gset lstep rstep K k
    · have : k ∈ S := h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem this]
    · have : k ∉ S := h
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem this]
  simp only [hind]
  rw [← tsum_subtype S (fun k : ℕ => ENNReal.ofReal (1 / (K * k + 1)))]
  let T : ℕ → ℝ≥0∞ := fun n => (Aset rstep n).indicator
        (fun ω => ENNReal.ofReal (1 / renewalU (q.map lstep) (level lstep 0 n ω))) ω
  have hex : ∀ k : S, ∃ n, ω ∈ Aset rstep n ∧ Lsum rstep n ω = -(k : ℕ) ∧
      (Lsum lstep n ω : ℝ) ≤ K * (k : ℕ) := fun k => k.2
  choose f hfA hfR hfL using hex
  have hinj : Function.Injective f := by
    intro k k' h
    have h1 := hfR k; have h2 := hfR k'
    rw [h] at h1
    apply Subtype.ext
    have : ((k : ℕ) : ℤ) = ((k' : ℕ) : ℤ) := by omega
    exact_mod_cast this
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj T)
  refine ENNReal.tsum_le_tsum fun k => ?_
  simp only [T, Set.indicator_of_mem (hfA k)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hU := one_le_renewalU (p := q.map lstep) (level lstep 0 (f k) ω)
  have hU2 := renewalU_le (p := q.map lstep) (level lstep 0 (f k) ω)
  have hlev : ((level lstep 0 (f k) ω : ℕ) : ℝ) ≤ K * (k : ℕ) := by
    have hL := hfL k
    unfold level
    have : (((0 : ℕ) : ℤ) + Lsum lstep (f k) ω).toNat = (Lsum lstep (f k) ω).toNat := by simp
    rw [this]
    have hKk : 0 ≤ K * (k : ℕ) := mul_nonneg hK (Nat.cast_nonneg _)
    rcases le_or_gt 0 (Lsum lstep (f k) ω) with h0 | h0
    · have : (((Lsum lstep (f k) ω).toNat : ℕ) : ℝ) = (Lsum lstep (f k) ω : ℝ) := by
        have : (((Lsum lstep (f k) ω).toNat : ℕ) : ℤ) = Lsum lstep (f k) ω := Int.toNat_of_nonneg h0
        exact_mod_cast this
      rw [this]; exact hL
    · rw [Int.toNat_of_nonpos h0.le]; simpa using hKk
  have hden : 0 < K * (k : ℕ) + 1 := by
    have := mul_nonneg hK (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ)); linarith
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem lintegral_tsum_A (rstep : α → ℤ) :
    ∑' n : ℕ, Phat q lstep 0 (Aset rstep n ∩ Bset lstep n) =
      ∫⁻ ω, ∑' n : ℕ, (Aset rstep n).indicator
        (fun ω => ENNReal.ofReal (1 / renewalU (q.map lstep) (level lstep 0 n ω))) ω ∂(Phat q lstep 0) := by
  rw [lintegral_tsum]
  · refine tsum_congr fun n => ?_
    rw [Phat_zero_A_inter_B, lintegral_indicator (measurableSet_Aset rstep n)]
  · intro n
    refine Measurable.aemeasurable (Measurable.indicator ?_ (measurableSet_Aset rstep n))
    exact (measurable_of_countable (fun l : ℕ => ENNReal.ofReal (1 / renewalU (q.map lstep) l))).comp
      (measurable_level 0 n)

/-- **TB1 (sufficient condition (G)).** If `P̂₀(G_k) ≥ p > 0` for all `k ≥ k₀`, then
`∑ₙ P̂₀(Aₙ ∩ Bₙ) = ∞`. -/
theorem tsum_Phat_zero_A_inter_B_eq_top {K p : ℝ} (hK : 0 ≤ K) (hp : 0 < p) {k0 : ℕ}
    (hG : ∀ k ≥ k0, p ≤ (Phat q lstep 0 (Gset lstep rstep K k)).toReal) :
    ∑' n : ℕ, Phat q lstep 0 (Aset rstep n ∩ Bset lstep n) = ⊤ := by
  rw [lintegral_tsum_A]
  refine top_unique ?_
  have h1 : ∑' k : ℕ, ENNReal.ofReal (1 / (K * k + 1)) * Phat q lstep 0 (Gset lstep rstep K k) ≤
      ∫⁻ ω, ∑' n : ℕ, (Aset rstep n).indicator
        (fun ω => ENNReal.ofReal (1 / renewalU (q.map lstep) (level lstep 0 n ω))) ω
          ∂(Phat q lstep 0) := by
    have : ∑' k : ℕ, ENNReal.ofReal (1 / (K * k + 1)) * Phat q lstep 0 (Gset lstep rstep K k) =
        ∫⁻ ω, ∑' k : ℕ, (Gset lstep rstep K k).indicator
          (fun _ => ENNReal.ofReal (1 / (K * k + 1))) ω ∂(Phat q lstep 0) := by
      rw [lintegral_tsum]
      · refine tsum_congr fun k => ?_
        rw [lintegral_indicator (measurableSet_Gset lstep rstep K k), setLIntegral_const]
      · intro k
        exact (measurable_const.indicator (measurableSet_Gset lstep rstep K k)).aemeasurable
    rw [this]
    exact lintegral_mono fun ω => tsum_G_le_tsum_A hK ω
  refine le_trans ?_ h1
  -- the harmonic lower bound
  set c : ℝ := p / (K * k0 + K + 1) with hc
  have hKk : 0 < K * k0 + K + 1 := by have := mul_nonneg hK (Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0); linarith
  have hcpos : 0 < c := div_pos hp hKk
  have hshift : ∑' k : ℕ, ENNReal.ofReal (c / (k + 1)) ≤
      ∑' k : ℕ, ENNReal.ofReal (1 / (K * k + 1)) * Phat q lstep 0 (Gset lstep rstep K k) := by
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k0)
      (fun k : ℕ => ENNReal.ofReal (1 / (K * k + 1)) * Phat q lstep 0 (Gset lstep rstep K k)))
    refine ENNReal.tsum_le_tsum fun k => ?_
    have hGk := hG (k + k0) (by omega)
    have hP : ENNReal.ofReal p ≤ Phat q lstep 0 (Gset lstep rstep K (k + k0)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Phat q lstep 0) (Gset lstep rstep K (k + k0)))]
      exact ENNReal.ofReal_le_ofReal hGk
    calc ENNReal.ofReal (c / (k + 1))
        ≤ ENNReal.ofReal (1 / (K * ((k + k0 : ℕ) : ℝ) + 1)) * ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hk0 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg k0
          push_cast
          rw [hc, div_div, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hK hk, mul_nonneg hK hk0, mul_nonneg (mul_nonneg hK hk) hk0,
            mul_nonneg hp.le (mul_nonneg hK hk), mul_nonneg hp.le hk]
      _ ≤ _ := mul_le_mul_right hP _
  refine le_trans ?_ hshift
  by_contra hlt
  push Not at hlt
  have hsum : Summable fun k : ℕ => c / (k + 1) := by
    have := ENNReal.summable_toReal hlt.ne
    refine this.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  have : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    have := hsum.mul_left (1 / c)
    refine this.congr fun k => ?_
    field_simp
  have h2 : Summable fun k : ℕ => 1 / (k : ℝ) := by
    rwa [← summable_nat_add_iff 1, show (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => 1 / ((n : ℝ) + 1) by funext n; push_cast; rfl]
  exact Real.not_summable_one_div_natCast h2

end

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
