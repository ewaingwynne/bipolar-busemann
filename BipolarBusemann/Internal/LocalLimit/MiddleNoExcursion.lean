/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.MiddlePigeonhole
public import BipolarBusemann.Infrastructure.Probability.HoeffdingMax

/-!
# Middle phase of Lemma A.1, step (M4): no excursion under the truncated law

Under `ν_y = truncLaw W y` the increments of the walk are i.i.d., bounded by `y`, with coordinate
means `m_c`.  If `N |m_c| ≤ q/8` then

* `no_excursion`: `P_{ν_y}[∃ j ∈ [1,N], ‖S(j)‖_∞ ≥ q/2] ≤ 4 N exp(-q²/(128 N y²))`
  (Hoeffding for the centred increments, bounded by `2y`, at each fixed time `j`, then a union
  bound over `j` and the two coordinates);
* `no_excursion_asymp`: for `y = ⌊n^γ⌋`, `q = ⌊n^α⌋`, `1 ≤ N ≤ n`, `n ≥ n₀` this is at most
  `4 n exp(-n^{2α-1-2γ}/512)`, which is `o(1/n)` since `2α - 1 - 2γ > 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory BipolarBusemann BipolarBusemann.Internal.Walk
open BipolarBusemann.Infrastructure.Probability BipolarBusemann.Infrastructure.Arith

namespace BipolarBusemann.Internal.LocalLimit

theorem abs_integral_truncLaw_le_y (W : Weights) {y : ℕ} {f : Step → ℝ} (hf : IsCoord f)
    (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal) : |∫ s, f s ∂truncLaw W y| ≤ y := by
  haveI := isProbabilityMeasure_truncLaw W hB
  have := norm_integral_le_of_norm_le_const (μ := truncLaw W y) (f := f) (C := (y : ℝ))
    ((ae_abs_le_truncLaw W hf).mono fun s hs => by simpa [Real.norm_eq_abs] using hs)
  simpa using this

/-- **(M4) No excursion under the truncated law.** -/
theorem no_excursion (W : Weights) {y N q : ℕ} (hy : 0 < y) (hq : 0 < q)
    (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal)
    (hd1 : (N : ℝ) * |∫ s, coord1 s ∂truncLaw W y| ≤ (q : ℝ) / 8)
    (hd2 : (N : ℝ) * |∫ s, coord2 s ∂truncLaw W y| ≤ (q : ℝ) / 8) :
    (Measure.infinitePi fun _ : ℕ => truncLaw W y)
        {ζ | ∃ j ∈ Finset.Icc 1 N, (q : ℝ) / 2 ≤ ‖ZwalkN ζ j‖} ≤
      ENNReal.ofReal (4 * N * Real.exp (-((q : ℝ) ^ 2 / (128 * N * (y : ℝ) ^ 2)))) := by
  haveI := isProbabilityMeasure_truncLaw W hB
  set κ := truncLaw W y with hκ
  set Q : Measure (ℕ → Step) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hε : (0 : ℝ) < (q : ℝ) / 4 := by positivity
  have hbpos : (0 : ℝ) < 2 * y := by positivity
  -- Hoeffding for each coordinate
  have key : ∀ f : Step → ℝ, IsCoord f →
      Q {ζ | ∃ j ∈ Finset.Icc 1 N,
        (q : ℝ) / 4 ≤ |∑ t ∈ Finset.range j, (f (ζ t) - ∫ s, f s ∂κ)|} ≤
        ENNReal.ofReal (2 * N * Real.exp (-(((q : ℝ) / 4) ^ 2 / (2 * N * (2 * (y : ℝ)) ^ 2)))) := by
    intro f hf
    have h := infinitePi_exists_deviation_le κ (f := f) (m := ∫ s, f s ∂κ) (b := 2 * y)
      (measurable_of_countable f) rfl ?_ hbpos N hε
    · simpa [neg_div] using h
    · have hm := abs_integral_truncLaw_le_y W hf hB
      filter_upwards [ae_abs_le_truncLaw W hf] with s hs
      calc |f s - ∫ s, f s ∂κ| ≤ |f s| + |∫ s, f s ∂κ| := abs_sub _ _
        _ ≤ y + y := add_le_add hs hm
        _ = 2 * y := by ring
  have hsub : {ζ : ℕ → Step | ∃ j ∈ Finset.Icc 1 N, (q : ℝ) / 2 ≤ ‖ZwalkN ζ j‖} ⊆
      {ζ | ∃ j ∈ Finset.Icc 1 N,
        (q : ℝ) / 4 ≤ |∑ t ∈ Finset.range j, (coord1 (ζ t) - ∫ s, coord1 s ∂κ)|} ∪
      {ζ | ∃ j ∈ Finset.Icc 1 N,
        (q : ℝ) / 4 ≤ |∑ t ∈ Finset.range j, (coord2 (ζ t) - ∫ s, coord2 s ∂κ)|} := by
    rintro ζ ⟨j, hj, hnorm⟩
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : ∑ t ∈ Finset.range j, (coord1 (ζ t) - ∫ s, coord1 s ∂κ) =
        ((ZwalkN ζ j).1 : ℝ) - j * ∫ s, coord1 s ∂κ := by
      rw [Finset.sum_sub_distrib, ← ZwalkN_fst_real]; simp
    have e2 : ∑ t ∈ Finset.range j, (coord2 (ζ t) - ∫ s, coord2 s ∂κ) =
        ((ZwalkN ζ j).2 : ℝ) - j * ∫ s, coord2 s ∂κ := by
      rw [Finset.sum_sub_distrib, ← ZwalkN_snd_real]; simp
    have hj1 : (j : ℝ) * |∫ s, coord1 s ∂κ| ≤ q / 8 :=
      le_trans (mul_le_mul_of_nonneg_right hjN (abs_nonneg _)) hd1
    have hj2 : (j : ℝ) * |∫ s, coord2 s ∂κ| ≤ q / 8 :=
      le_trans (mul_le_mul_of_nonneg_right hjN (abs_nonneg _)) hd2
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [Prod.norm_def, le_max_iff] at hnorm
    rcases hnorm with h | h
    · left
      refine ⟨j, hj, ?_⟩
      rw [e1]
      rw [Int.norm_eq_abs] at h
      have : |((ZwalkN ζ j).1 : ℝ)| ≤ |((ZwalkN ζ j).1 : ℝ) - j * ∫ s, coord1 s ∂κ| +
          |(j : ℝ) * ∫ s, coord1 s ∂κ| := by
        calc _ = |(((ZwalkN ζ j).1 : ℝ) - j * ∫ s, coord1 s ∂κ) + j * ∫ s, coord1 s ∂κ| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hj0] at this
      linarith
    · right
      refine ⟨j, hj, ?_⟩
      rw [e2]
      rw [Int.norm_eq_abs] at h
      have : |((ZwalkN ζ j).2 : ℝ)| ≤ |((ZwalkN ζ j).2 : ℝ) - j * ∫ s, coord2 s ∂κ| +
          |(j : ℝ) * ∫ s, coord2 s ∂κ| := by
        calc _ = |(((ZwalkN ζ j).2 : ℝ) - j * ∫ s, coord2 s ∂κ) + j * ∫ s, coord2 s ∂κ| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hj0] at this
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (key _ isCoord_fst) (key _ isCoord_snd)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have : (((q : ℝ) / 4) ^ 2 / (2 * N * (2 * (y : ℝ)) ^ 2)) = (q : ℝ) ^ 2 / (128 * N * (y : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · have : (0 : ℝ) < N := by exact_mod_cast h0
      field_simp; ring
  rw [this]; ring

open Filter in
/-- **(M4), asymptotic form**: for `y = ⌊n^γ⌋`, `q = ⌊n^α⌋`, every `1 ≤ N ≤ n`, `n ≥ n₀`, the
free segment of `N` steps under `ν_y` leaves the sup-norm ball of radius `q/2` with probability at
most `4 n exp(-n^{2α-1-2γ}/512)`. -/
theorem no_excursion_asymp (W : Weights) {α γ : ℝ} (hw : MiddleWindow W.η α γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, 1 ≤ N → N ≤ n →
      (1 / 2 : ℝ) ≤ (W.nu (truncSet (yOf γ n))).toReal ∧
      (Measure.infinitePi fun _ : ℕ => truncLaw W (yOf γ n))
          {ζ | ∃ j ∈ Finset.Icc 1 N, (qOf α n : ℝ) / 2 ≤ ‖ZwalkN ζ j‖} ≤
        ENNReal.ofReal (4 * n * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512))) := by
  obtain ⟨n₁, h1⟩ := exists_n0_pow_trunc W hw
  obtain ⟨n₂, h2⟩ := exists_n0_drift W hw
  refine ⟨max n₁ n₂, fun n hn N hN1 hNn => ?_⟩
  have hn1 := h1 n (le_trans (le_max_left _ _) hn)
  have hn2 := h2 n (le_trans (le_max_right _ _) hn) N hNn
  have hn1' : 1 ≤ n := hn1.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hB : 1 / 2 ≤ (W.nu (truncSet (yOf γ n))).toReal := by
    have hp := hn1.2 N hNn
    have hp1 : (W.nu (truncSet (yOf γ n))).toReal ≤ 1 := by
      have : W.nu (truncSet (yOf γ n)) ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    exact hp.trans (pow_le_of_le_one ENNReal.toReal_nonneg hp1 (by omega))
  refine ⟨hB, ?_⟩
  have hy := yOf_pos hw.gamma_pos.le hn1'
  have hq : 0 < qOf α n := Nat.floor_pos.2 (one_le_natCast_rpow hn1' hw.alpha_pos.le)
  have hd1 := (hn2 _ isCoord_fst (integral_Lstep W)).2
  have hd2 := (hn2 _ isCoord_snd (integral_Rstep W)).2
  have hmain := no_excursion W hy hq hB hd1 hd2
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hyR : (0 : ℝ) < yOf γ n := by exact_mod_cast hy
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hqlow := half_rpow_le_qOf hw.alpha_pos.le hn1'
  have hyup := yOf_le hw.gamma_pos.le n
  have hexp : (n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512 ≤
      (qOf α n : ℝ) ^ 2 / (128 * N * (yOf γ n : ℝ) ^ 2) := by
    have hpow : (n : ℝ) ^ (2 * α) =
        (n : ℝ) ^ (2 * α - 1 - 2 * γ) * n * (n : ℝ) ^ (2 * γ) := by
      rw [show 2 * α = (2 * α - 1 - 2 * γ) + 1 + 2 * γ by ring, Real.rpow_add hn0,
        Real.rpow_add hn0, Real.rpow_one]
      ring_nf
    have hα2 : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num; ring_nf
    have hγ2 : ((n : ℝ) ^ γ) ^ 2 = (n : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num; ring_nf
    have hq2 : (n : ℝ) ^ (2 * α) / 4 ≤ (qOf α n : ℝ) ^ 2 := by
      rw [← hα2]
      have := pow_le_pow_left₀ (by positivity) hqlow 2
      nlinarith
    have hy2 : (yOf γ n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * γ) := by
      rw [← hγ2]; exact pow_le_pow_left₀ hyR.le hyup 2
    have hA : 0 ≤ (n : ℝ) ^ (2 * α - 1 - 2 * γ) := Real.rpow_nonneg hn0.le _
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h3 : (N : ℝ) * (yOf γ n : ℝ) ^ 2 ≤ n * (n : ℝ) ^ (2 * γ) :=
      mul_le_mul hNn' hy2 (by positivity) hn0.le
    calc (n : ℝ) ^ (2 * α - 1 - 2 * γ) * (128 * N * (yOf γ n : ℝ) ^ 2)
        = 128 * (n : ℝ) ^ (2 * α - 1 - 2 * γ) * (N * (yOf γ n : ℝ) ^ 2) := by ring
      _ ≤ 128 * (n : ℝ) ^ (2 * α - 1 - 2 * γ) * (n * (n : ℝ) ^ (2 * γ)) := by gcongr
      _ = 512 * ((n : ℝ) ^ (2 * α) / 4) := by rw [hpow]; ring
      _ ≤ 512 * (qOf α n : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hN' : (N : ℝ) ≤ n := hNn'
  calc 4 * (N : ℝ) * Real.exp (-((qOf α n : ℝ) ^ 2 / (128 * N * (yOf γ n : ℝ) ^ 2)))
      ≤ 4 * (n : ℝ) * Real.exp (-((n : ℝ) ^ (2 * α - 1 - 2 * γ) / 512)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg hexp)) (Real.exp_pos _).le
          (by positivity)

end BipolarBusemann.Internal.LocalLimit

end
