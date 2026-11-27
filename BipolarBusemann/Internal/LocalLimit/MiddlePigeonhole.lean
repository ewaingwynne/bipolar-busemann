/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Internal.LocalLimit.MiddleTruncation
public import BipolarBusemann.Infrastructure.Probability.Pigeonhole

/-!
# Middle phase of Lemma A.1, step (M3): the pigeonhole under the truncated law

With `M2 W = E |X|₂²` and `K1 W = 2 √(M2 W)` (so `K₁² = 4 E |X|₂²`), the walk `ZwalkN` with
i.i.d. increments of law `ν_y = truncLaw W y` satisfies (`pigeonhole_mass`): for every `N` with
`K₁² N ≥ 1` and `ν(B_y) ≥ 1/2` there is `x* ∈ ℤ²` with

* `|x*ᶜ - N m_c| ≤ K₁ √N` for the two coordinates (`m_c` the coordinate means under `ν_y`), and
* `P_{ν_y}[S(N) = x*] ≥ 1/(18 K₁² N)`.

Proof: Chebyshev in both coordinates (variance of `ν_y` at most `2 E |X|²` by `ν(B_y) ≥ 1/2`), a
box of at most `(2 K₁ √N + 1)² ≤ 9 K₁² N` lattice points, and the pigeonhole.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory BipolarBusemann BipolarBusemann.Internal.Walk
open BipolarBusemann.Infrastructure.Probability BipolarBusemann.Infrastructure.Arith

namespace BipolarBusemann.Internal.LocalLimit

/-- `E |X|₂² = E L² + E R²`. -/
noncomputable def M2 (W : Weights) : ℝ :=
  ∫ s, (((s.vec.1 : ℤ) : ℝ) ^ 2 + ((s.vec.2 : ℤ) : ℝ) ^ 2) ∂W.nu

/-- The constant `K₁ = 2 √(E |X|₂²)`, so `K₁² = 4 E |X|₂²`. -/
noncomputable def K1 (W : Weights) : ℝ := 2 * Real.sqrt (M2 W)

theorem M2_pos (W : Weights) : 0 < M2 W := by
  have h1 := (isCoord_fst.integrable_sq W)
  have h2 := (isCoord_snd.integrable_sq W)
  have hg : Integrable (fun s : Step => (((s.vec.1 : ℤ) : ℝ) ^ 2 + ((s.vec.2 : ℤ) : ℝ) ^ 2)) W.nu :=
    h1.add h2
  have hnn : 0 ≤ᵐ[W.nu] (fun s : Step => (((s.vec.1 : ℤ) : ℝ) ^ 2 + ((s.vec.2 : ℤ) : ℝ) ^ 2)) :=
    ae_of_all _ fun s => by positivity
  have h3 := setIntegral_le_integral hg hnn (s := {Step.east})
  rw [integral_singleton] at h3
  unfold M2
  refine lt_of_lt_of_le ?_ h3
  simp only [Step.vec, smul_eq_mul]
  have hc : 0 < W.nu.real {Step.east} := by
    rw [measureReal_def, nu_singleton, nuMass_east]
    exact ENNReal.toReal_pos (c_pos W).ne' (c_ne_top W)
  norm_num
  exact hc

theorem K1_pos (W : Weights) : 0 < K1 W := by
  unfold K1; have := M2_pos W; positivity

theorem K1_sq (W : Weights) : K1 W ^ 2 = 4 * M2 W := by
  unfold K1; rw [mul_pow, Real.sq_sqrt (M2_pos W).le]; norm_num

theorem isProbabilityMeasure_truncLaw (W : Weights) {y : ℕ}
    (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal) : IsProbabilityMeasure (truncLaw W y) := by
  have hne : W.nu (truncSet y) ≠ 0 := by
    intro h; rw [h] at hB; norm_num at hB
  exact cond_isProbabilityMeasure hne

theorem ae_abs_le_truncLaw (W : Weights) {y : ℕ} {f : Step → ℝ} (hf : IsCoord f) :
    ∀ᵐ s ∂truncLaw W y, |f s| ≤ (y : ℝ) := by
  unfold truncLaw
  filter_upwards [ae_cond_mem (μ := W.nu) (measurableSet_truncSet y)] with s hs
  exact (hf s).trans hs

theorem memLp_truncLaw (W : Weights) {y : ℕ} {f : Step → ℝ} (hf : IsCoord f)
    [IsProbabilityMeasure (truncLaw W y)] : MemLp f 2 (truncLaw W y) :=
  MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (y : ℝ)
    ((ae_abs_le_truncLaw W hf).mono fun s hs => by simpa [Real.norm_eq_abs] using hs)

theorem variance_truncLaw_le (W : Weights) {y : ℕ} {f : Step → ℝ} (hf : IsCoord f)
    (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal) :
    variance f (truncLaw W y) ≤ 2 * ∫ s, f s ^ 2 ∂W.nu := by
  have hprob := isProbabilityMeasure_truncLaw W hB
  have h1 := variance_le_expectation_sq (μ := truncLaw W y)
    (measurable_of_countable f).aestronglyMeasurable
  refine h1.trans ?_
  have e : (truncLaw W y)[f ^ 2] = ((W.nu (truncSet y)).toReal)⁻¹ * ∫ s in truncSet y, f s ^ 2 ∂W.nu :=
    by
      unfold truncLaw
      exact integral_cond_eq W.nu (truncSet y) (fun s => f s ^ 2)
  rw [e]
  have h2 : ∫ s in truncSet y, f s ^ 2 ∂W.nu ≤ ∫ s, f s ^ 2 ∂W.nu :=
    setIntegral_le_integral (hf.integrable_sq W) (ae_of_all _ fun s => sq_nonneg _)
  have h3 : ((W.nu (truncSet y)).toReal)⁻¹ ≤ 2 := by
    calc ((W.nu (truncSet y)).toReal)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hB
      _ = 2 := by norm_num
  have h4 : 0 ≤ ∫ s in truncSet y, f s ^ 2 ∂W.nu := setIntegral_nonneg (measurableSet_truncSet y) fun s _ => sq_nonneg _
  calc ((W.nu (truncSet y)).toReal)⁻¹ * ∫ s in truncSet y, f s ^ 2 ∂W.nu
      ≤ 2 * ∫ s, f s ^ 2 ∂W.nu := mul_le_mul h3 h2 h4 (by norm_num)

/-- The first coordinate of a step, as a real number. -/
noncomputable abbrev coord1 : Step → ℝ := fun s => ((s.vec.1 : ℤ) : ℝ)

/-- The second coordinate of a step, as a real number. -/
noncomputable abbrev coord2 : Step → ℝ := fun s => ((s.vec.2 : ℤ) : ℝ)

theorem ZwalkN_fst_real (ζ : ℕ → Step) (N : ℕ) :
    (((ZwalkN ζ N).1 : ℤ) : ℝ) = ∑ t ∈ Finset.range N, coord1 (ζ t) := by
  simp [ZwalkN, Prod.fst_sum]

theorem ZwalkN_snd_real (ζ : ℕ → Step) (N : ℕ) :
    (((ZwalkN ζ N).2 : ℤ) : ℝ) = ∑ t ∈ Finset.range N, coord2 (ζ t) := by
  simp [ZwalkN, Prod.snd_sum]

theorem measurable_ZwalkN (N : ℕ) : Measurable fun ζ : ℕ → Step => ZwalkN ζ N :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_from_top (f := Step.vec)).comp (measurable_pi_apply i)

/-- **(M3) Pigeonhole under the truncated law.** -/
theorem pigeonhole_mass (W : Weights) {y N : ℕ}
    (hB : 1 / 2 ≤ (W.nu (truncSet y)).toReal) (hK : 1 ≤ K1 W ^ 2 * N) :
    ∃ x : ℤ × ℤ,
      |(x.1 : ℝ) - N * ∫ s, coord1 s ∂truncLaw W y| ≤ K1 W * Real.sqrt N ∧
      |(x.2 : ℝ) - N * ∫ s, coord2 s ∂truncLaw W y| ≤ K1 W * Real.sqrt N ∧
      ENNReal.ofReal (1 / (18 * (K1 W ^ 2 * N))) ≤
        (Measure.infinitePi fun _ : ℕ => truncLaw W y) {ζ | ZwalkN ζ N = x} := by
  have hprob := isProbabilityMeasure_truncLaw W hB
  set κ := truncLaw W y with hκ
  set Q : Measure (ℕ → Step) := Measure.infinitePi fun _ : ℕ => κ with hQ
  have hK1 := K1_pos W
  have hN : (1 : ℝ) ≤ N := by
    by_contra h
    have : (N : ℝ) = 0 := by
      have : N = 0 := by
        by_contra h0; exact h (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)
      simp [this]
    rw [this] at hK; norm_num at hK
  have hN0 : (0 : ℝ) < N := by linarith
  set a : ℝ := K1 W * Real.sqrt N with ha
  have ha2 : a ^ 2 = K1 W ^ 2 * N := by
    rw [ha, mul_pow, Real.sq_sqrt hN0.le]
  have hapos : 0 < a := by positivity
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a ^ 2 < 1 := by nlinarith
    linarith
  set m1 := ∫ s, coord1 s ∂κ with hm1
  set m2 := ∫ s, coord2 s ∂κ with hm2
  have hv1 := variance_truncLaw_le W isCoord_fst hB
  have hv2 := variance_truncLaw_le W isCoord_snd hB
  have hM2 : ∫ s, coord1 s ^ 2 ∂W.nu + ∫ s, coord2 s ^ 2 ∂W.nu = M2 W := by
    unfold M2
    rw [integral_add (isCoord_fst.integrable_sq W) (isCoord_snd.integrable_sq W)]
  -- Chebyshev for both coordinates
  have c1 := chebyshev_iid_sum κ (measurable_of_countable coord1) (memLp_truncLaw W isCoord_fst) N hapos
  have c2 := chebyshev_iid_sum κ (measurable_of_countable coord2) (memLp_truncLaw W isCoord_snd) N hapos
  set Bad : Set (ℕ → Step) :=
    {ζ | a ≤ |∑ t ∈ Finset.range N, coord1 (ζ t) - N * m1|} ∪
      {ζ | a ≤ |∑ t ∈ Finset.range N, coord2 (ζ t) - N * m2|} with hBad
  have hQBad : Q Bad ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add c1 c2).trans ?_
    have hvar_nn1 : 0 ≤ variance coord1 κ := variance_nonneg _ _
    have hvar_nn2 : 0 ≤ variance coord2 κ := variance_nonneg _ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div, ← mul_add, ha2, div_le_iff₀ (by positivity)]
    have hsum : variance coord1 κ + variance coord2 κ ≤ 2 * M2 W := by linarith
    have h4 : K1 W ^ 2 = 4 * M2 W := K1_sq W
    calc (N : ℝ) * (variance coord1 κ + variance coord2 κ) ≤ N * (2 * M2 W) :=
          mul_le_mul_of_nonneg_left hsum hN0.le
      _ = 1 / 2 * (K1 W ^ 2 * N) := by rw [h4]; ring
  set Good : Set (ℕ → Step) :=
    {ζ | |∑ t ∈ Finset.range N, coord1 (ζ t) - N * m1| < a ∧
      |∑ t ∈ Finset.range N, coord2 (ζ t) - N * m2| < a} with hGood
  have hunion : (Set.univ : Set (ℕ → Step)) ⊆ Good ∪ Bad := by
    intro ζ _
    by_cases h1 : a ≤ |∑ t ∈ Finset.range N, coord1 (ζ t) - N * m1|
    · exact Or.inr (Or.inl h1)
    by_cases h2 : a ≤ |∑ t ∈ Finset.range N, coord2 (ζ t) - N * m2|
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨not_le.1 h1, not_le.1 h2⟩
  have hQGood : ENNReal.ofReal (1 / 2) ≤ Q Good := by
    have h1 : (1 : ℝ≥0∞) ≤ Q Good + Q Bad := by
      calc (1 : ℝ≥0∞) = Q Set.univ := (measure_univ).symm
        _ ≤ Q (Good ∪ Bad) := measure_mono hunion
        _ ≤ _ := measure_union_le _ _
    have h2 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) ≤ Q Good :=
      tsub_le_iff_right.2 (h1.trans (add_le_add_right hQBad _))
    have h3 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      congr 1; norm_num
    rwa [h3] at h2
  obtain ⟨F, hFmem, hFcard⟩ := exists_box_finset (N * m1) (N * m2) a hapos.le
  have hsub : Good ⊆ (fun ζ : ℕ → Step => ZwalkN ζ N) ⁻¹' (F : Set (ℤ × ℤ)) := by
    intro ζ hζ
    simp only [Set.mem_preimage, Finset.mem_coe, hFmem]
    rw [ZwalkN_fst_real, ZwalkN_snd_real]
    exact ⟨hζ.1.le, hζ.2.le⟩
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have : Good ⊆ ∅ := by simpa using hsub
    have h0 : Q Good = 0 := measure_mono_null this measure_empty
    rw [h0] at hQGood
    simp at hQGood
  obtain ⟨x, hxF, hx⟩ := exists_point_mass_ge Q (fun ζ : ℕ → Step => ZwalkN ζ N)
    F hFne
  have hxbox := (hFmem x).1 hxF
  refine ⟨x, hxbox.1, hxbox.2, ?_⟩
  have hq1 : Q ((fun ζ : ℕ → Step => ZwalkN ζ N) ⁻¹' {x}) ≤ 1 := prob_le_one
  have hset : (fun ζ : ℕ → Step => ZwalkN ζ N) ⁻¹' {x} = {ζ | ZwalkN ζ N = x} := rfl
  rw [hset] at hx
  have hmass : ENNReal.ofReal (1 / 2) ≤ F.card * Q {ζ | ZwalkN ζ N = x} :=
    hQGood.trans ((measure_mono hsub).trans hx)
  have hfin : Q {ζ | ZwalkN ζ N = x} ≠ ⊤ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hmass
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hcardpos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.2 hFne
  have hcard9 : (F.card : ℝ) ≤ 9 * (K1 W ^ 2 * N) := by
    calc (F.card : ℝ) ≤ (2 * a + 1) ^ 2 := hFcard
      _ ≤ 9 * a ^ 2 := by nlinarith
      _ = _ := by rw [ha2]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hqnn : 0 ≤ (Q {ζ | ZwalkN ζ N = x}).toReal := ENNReal.toReal_nonneg
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end BipolarBusemann.Internal.LocalLimit

end
