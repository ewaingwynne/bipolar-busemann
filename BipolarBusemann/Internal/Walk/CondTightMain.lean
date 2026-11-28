module

public import BipolarBusemann.Internal.Walk.CondTightCS
public import BipolarBusemann.Infrastructure.Walk.Cond.TightRMax
public import BipolarBusemann.Internal.Walk.StepLaw

/-!
# Step V4: the start segment and tightness of the conditioned walk's polygonal path (packet IP4)

* `exists_start_small`: for `κ, η > 0` there is `b > 0` with
  `P̂₀[sup_{u ≤ 2b} ‖X_n(u)‖ > κ] ≤ η` for all large `n` (`X_n = polyDiffusive W n`), from the
  Doob bound `P̂₀[max_{j ≤ m} L̂_j ≥ K √m] ≤ C/K` (`Phat_zero_max_le`) for the first coordinate and
  the `L²`-maximal bound for the second one (`Phat_zero_Rmax_le`);
* `Phat_lev_lt_le`: `P̂₀[L̂_m < x₀] ≤ U(x₀) P[T > m] ≤ (x₀ + 1) C₀/√(m+1)` (K5 and F1);
* `polyWalk_shift`, `dist_polyWalk_shift`, `polyOsc_subset`: Markov decomposition of the
  oscillation event at the deterministic time `m = ⌊b n⌋`;
* `exists_delta_polyOsc_Phat0`: the oscillation bound of the polygonal path under `P̂₀`, uniformly in
  `n`; it combines the start segment, `P̂₀[L̂_m < a √n]`, the Markov property
  (`Phat_inter_shift_le`) and the Cauchy–Schwarz comparison `exists_delta_osc_Phat` from levels
  `≥ a √n`;
* `isTightMeasureSet_polyDiffusive_Phat`: tightness of the laws of `polyDiffusive W n` under `P̂₀`
  in `C(ℝ≥0, ℝ × ℝ)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
open BipolarBusemann.Infrastructure.Walk.Donsker BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.Cond
  BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

theorem abs_polyFun_le_of_partial {a : ℕ → ℝ} {n M : ℕ} {B : ℝ}
    (hM : ∀ j ≤ M, |∑ i ∈ Finset.range j, a i| ≤ B) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < M) :
    |polyFun a n u| ≤ (√(n : ℝ))⁻¹ * B := by
  rw [polyFun_eq_floor hu]
  set f := ⌊(n : ℝ) * u⌋₊ with hf
  have hu0 : 0 ≤ (n : ℝ) * u := by positivity
  have hge : (f : ℝ) ≤ (n : ℝ) * u := Nat.floor_le hu0
  have hlt : (n : ℝ) * u < f + 1 := Nat.lt_floor_add_one _
  set θ := (n : ℝ) * u - f with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hfM : f + 1 ≤ M := by
    have : (f : ℝ) < M := lt_of_le_of_lt hge hnu
    exact_mod_cast this
  have h1 := hM f (by omega)
  have h2 := hM (f + 1) hfM
  rw [Finset.sum_range_succ] at h2
  have e : ∑ i ∈ Finset.range f, a i + θ * a f =
      (1 - θ) * ∑ i ∈ Finset.range f, a i + θ * (∑ i ∈ Finset.range f, a i + a f) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |(1 - θ) * ∑ i ∈ Finset.range f, a i + θ * (∑ i ∈ Finset.range f, a i + a f)|
      ≤ |(1 - θ) * ∑ i ∈ Finset.range f, a i| + |θ * (∑ i ∈ Finset.range f, a i + a f)| :=
        abs_add_le _ _
    _ = (1 - θ) * |∑ i ∈ Finset.range f, a i| + θ * |∑ i ∈ Finset.range f, a i + a f| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * B + θ * B := by
        gcongr
    _ = B := by ring

/-- Shift of the polygonal interpolation by `m` steps. -/
theorem polyFun_shift (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    polyFun (fun i => a (m + i)) n s =
      polyFun a n (s + (m : ℝ) / n) - polyFun a n ((m : ℝ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨K, hK⟩ := exists_nat_ge ((n : ℝ) * s)
  have hmn : (n : ℝ) * ((m : ℝ) / n) = m := by field_simp
  have h1 : (n : ℝ) * (s + (m : ℝ) / n) ≤ ((m + K : ℕ) : ℝ) := by
    rw [mul_add, hmn]; push_cast; linarith
  have h2 : (n : ℝ) * ((m : ℝ) / n) ≤ (m : ℝ) := hmn.le
  rw [polyFun_eq_sum hK, polyFun_eq_sum h1, polyFun_eq_sum (N := m) h2, Finset.sum_range_add]
  have e1 : ∑ i ∈ Finset.range m, a i * unitClamp ((n : ℝ) * (s + (m : ℝ) / n) - i) =
      ∑ i ∈ Finset.range m, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hi
    have hh : 1 ≤ (n : ℝ) * (s + (m : ℝ) / n) - i := by
      rw [mul_add, hmn]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hs]
    rw [unitClamp_of_one_le hh, mul_one]
  have e2 : ∑ i ∈ Finset.range m, a i * unitClamp ((n : ℝ) * ((m : ℝ) / n) - i) =
      ∑ i ∈ Finset.range m, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hi
    have hh : 1 ≤ (n : ℝ) * ((m : ℝ) / n) - i := by rw [hmn]; linarith
    rw [unitClamp_of_one_le hh, mul_one]
  have e3 : ∑ j ∈ Finset.range K, a (m + j) * unitClamp ((n : ℝ) * (s + (m : ℝ) / n) - ((m + j : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range K, a (m + j) * unitClamp ((n : ℝ) * s - j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [mul_add, hmn]; push_cast; ring
  rw [e1, e2, e3]
  ring

variable (W : Weights)

theorem Lsum_Rstep_eq_mul (N : ℕ) (ζ : ℕ → Step) :
    ((Lsum Rstep N ζ : ℤ) : ℝ) = W.sigmaR * ∑ i ∈ Finset.range N, normStepY W i ζ := by
  have hR := (sigmaR_pos W).ne'
  rw [sum_lsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normStepY]
  field_simp

theorem floor_succ_facts {b : ℝ} (hb : 0 < b) {n : ℕ} (hbn : 1 ≤ b * n) :
    1 ≤ ⌊2 * b * n⌋₊ + 1 ∧ (((⌊2 * b * n⌋₊ + 1 : ℕ)) : ℝ) ≤ 3 * b * n ∧
      2 * b * n < (((⌊2 * b * n⌋₊ + 1 : ℕ)) : ℝ) := by
  have hfl : ((⌊2 * b * n⌋₊ : ℕ) : ℝ) ≤ 2 * b * n := Nat.floor_le (by positivity)
  refine ⟨by omega, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; exact Nat.lt_floor_add_one _

/-- The partial-sum event for the first coordinate. -/
theorem startL_bound {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) {n : ℕ} (hn : 0 < n) (hbn : 1 ≤ b * n) :
    (Phat W.nu Lstep 0 {ζ | ∃ j ≤ ⌊2 * b * n⌋₊ + 1,
        κ * W.sigmaL * √(n : ℝ) < |((Lsum Lstep j ζ : ℤ) : ℝ)|}).toReal ≤
      2 * driftConst W.nu Lstep * persistConst (W.nu.map Lstep) * √(3 * b) / (κ * W.sigmaL) := by
  have hσL := sigmaL_pos W
  obtain ⟨hM1, hM3, -⟩ := floor_succ_facts hb hbn
  set M := ⌊2 * b * n⌋₊ + 1 with hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3b0 : 0 < √(3 * b) := Real.sqrt_pos.2 (by positivity)
  have hsM : √(M : ℝ) ≤ √(3 * b) * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [hM3])
  have hKpos : 0 < κ * W.sigmaL / √(3 * b) := by positivity
  set K := κ * W.sigmaL / √(3 * b) with hK
  have hKM : K * √(M : ℝ) ≤ κ * W.sigmaL * √(n : ℝ) := by
    calc K * √(M : ℝ) ≤ K * (√(3 * b) * √(n : ℝ)) := mul_le_mul_of_nonneg_left hsM hKpos.le
      _ = κ * W.sigmaL * √(n : ℝ) := by rw [hK]; field_simp
  set P := Phat W.nu Lstep 0
  have hae := ae_Lsum_nonneg (q := W.nu) (lstep := Lstep) M
  have hnull : P {ζ | ¬ ∀ j ≤ M, 0 ≤ Lsum Lstep j ζ} = 0 := by
    rw [ae_iff] at hae; exact hae
  have hsubL : {ζ : ℕ → Step | ∃ j ≤ M, κ * W.sigmaL * √(n : ℝ) < |((Lsum Lstep j ζ : ℤ) : ℝ)|} ⊆
      {ζ | ∃ j ≤ M, K * √(M : ℝ) ≤ ((Lsum Lstep j ζ : ℤ) : ℝ)} ∪
        {ζ | ¬ ∀ j ≤ M, 0 ≤ Lsum Lstep j ζ} := by
    rintro ζ ⟨j, hj, h⟩
    by_cases hall : ∀ j ≤ M, 0 ≤ Lsum Lstep j ζ
    · left
      refine ⟨j, hj, ?_⟩
      have h0 : (0 : ℝ) ≤ ((Lsum Lstep j ζ : ℤ) : ℝ) := by exact_mod_cast hall j hj
      rw [abs_of_nonneg h0] at h
      linarith
    · right; exact hall
  have h1 : P {ζ : ℕ → Step | ∃ j ≤ M, κ * W.sigmaL * √(n : ℝ) < |((Lsum Lstep j ζ : ℤ) : ℝ)|} ≤
      P {ζ | ∃ j ≤ M, K * √(M : ℝ) ≤ ((Lsum Lstep j ζ : ℤ) : ℝ)} := by
    calc _ ≤ P ({ζ | ∃ j ≤ M, K * √(M : ℝ) ≤ ((Lsum Lstep j ζ : ℤ) : ℝ)} ∪
          {ζ | ¬ ∀ j ≤ M, 0 ≤ Lsum Lstep j ζ}) := measure_mono hsubL
      _ ≤ P {ζ | ∃ j ≤ M, K * √(M : ℝ) ≤ ((Lsum Lstep j ζ : ℤ) : ℝ)} +
          P {ζ | ¬ ∀ j ≤ M, 0 ≤ Lsum Lstep j ζ} := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans ?_
  refine (Phat_zero_max_le (q := W.nu) (lstep := Lstep) hM1 hKpos).trans (le_of_eq ?_)
  rw [hK]; field_simp

/-- The partial-sum event for the second coordinate. -/
theorem startR_bound {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) {n : ℕ} (hn : 0 < n) (hbn : 1 ≤ b * n) :
    (Phat W.nu Lstep 0 {ζ | ∃ j ≤ ⌊2 * b * n⌋₊ + 1,
        κ * W.sigmaR * √(n : ℝ) < |((Lsum Rstep j ζ : ℤ) : ℝ)|}).toReal ≤
      12 * (3 * ∫ s, bound W.nu Lstep Rstep s ^ 2 ∂W.nu) / (κ ^ 2 * W.sigmaR ^ 2) * b +
        2 * (rDriftConst W.nu Lstep Rstep * (2 * persistConst (W.nu.map Lstep))) * √(3 * b) /
          (κ * W.sigmaR) := by
  have hσR := sigmaR_pos W
  have hR := rstepData_nu W
  obtain ⟨hM1, hM3, -⟩ := floor_succ_facts hb hbn
  set M := ⌊2 * b * n⌋₊ + 1 with hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  have h3b0 : 0 < √(3 * b) := Real.sqrt_pos.2 (by positivity)
  have hsM : √(M : ℝ) ≤ √(3 * b) * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [hM3])
  set V := 3 * ∫ s, bound W.nu Lstep Rstep s ^ 2 ∂W.nu with hV
  set CR := rDriftConst W.nu Lstep Rstep * (2 * persistConst (W.nu.map Lstep)) with hCR
  have hV0 : 0 ≤ V := mul_nonneg (by norm_num) (integral_nonneg fun s => sq_nonneg _)
  have hCR0 : 0 ≤ CR := by
    have := rDriftConst_nonneg (q := W.nu) (lstep := Lstep) (rstep := Rstep)
    have := persistConst_pos (p := W.nu.map Lstep)
    positivity
  set lam : ℝ := κ * W.sigmaR * √(n : ℝ) / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hmom := integrable_Rstep_moment W
  have hPR := Phat_zero_Rmax_le (q := W.nu) (lstep := Lstep) (rstep := Rstep) hR W.η_pos hmom M hlam0
  have hPR' : (Phat W.nu Lstep 0 {ζ | ∃ j ≤ M, κ * W.sigmaR * √(n : ℝ) <
      |((Lsum Rstep j ζ : ℤ) : ℝ)|}).toReal ≤ V * M / lam ^ 2 + CR * √(M : ℝ) / lam := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans (hPR.trans (le_of_eq ?_))
    · rintro ζ ⟨j, hj, h⟩
      refine ⟨j, hj, ?_⟩
      have : 2 * lam = κ * W.sigmaR * √(n : ℝ) := by rw [hlam]; ring
      rw [this]; exact h.le
    · rw [hV, hCR]; ring
  have hlam2 : lam ^ 2 = κ ^ 2 * W.sigmaR ^ 2 * n / 4 := by
    rw [hlam, div_pow, mul_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring
  have hPR1 : V * M / lam ^ 2 ≤ 12 * V / (κ ^ 2 * W.sigmaR ^ 2) * b := by
    calc V * M / lam ^ 2 ≤ V * (3 * b * n) / lam ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 hV0) (by positivity)
      _ = _ := by rw [hlam2]; field_simp; ring
  have hPR2 : CR * √(M : ℝ) / lam ≤ 2 * CR * √(3 * b) / (κ * W.sigmaR) := by
    have h1 : CR * √(M : ℝ) ≤ CR * (√(3 * b) * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsM hCR0
    calc CR * √(M : ℝ) / lam ≤ CR * (√(3 * b) * √(n : ℝ)) / lam :=
          div_le_div_of_nonneg_right h1 hlam0.le
      _ = _ := by rw [hlam]; field_simp
  linarith

theorem start_subset {κ b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) (hbn : 1 ≤ b * n) :
    {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0} ⊆
      {ζ | ∃ j ≤ ⌊2 * b * n⌋₊ + 1, κ * W.sigmaL * √(n : ℝ) < |((Lsum Lstep j ζ : ℤ) : ℝ)|} ∪
      {ζ | ∃ j ≤ ⌊2 * b * n⌋₊ + 1, κ * W.sigmaR * √(n : ℝ) < |((Lsum Rstep j ζ : ℤ) : ℝ)|} := by
  have hσL := sigmaL_pos W
  have hσR := sigmaR_pos W
  obtain ⟨hM1, hM3, hMlt⟩ := floor_succ_facts hb hbn
  set M := ⌊2 * b * n⌋₊ + 1 with hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  rintro ζ ⟨u, hu, hlt⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨hL, hR'⟩ := hcon
  have hnu : (n : ℝ) * (u : ℝ) < M := by
    calc (n : ℝ) * (u : ℝ) ≤ n * (2 * b) := mul_le_mul_of_nonneg_left hu hnpos.le
      _ = 2 * b * n := by ring
      _ < M := hMlt
  have hx : |polyFun (fun i => normStepX W i ζ) n (u : ℝ)| ≤ κ := by
    have := abs_polyFun_le_of_partial (a := fun i => normStepX W i ζ) (n := n) (M := M)
      (B := κ * √(n : ℝ)) (fun j hj => by
        have h1 := hL j hj
        have e := Lsum_Lstep_eq_mul W j ζ
        rw [e, abs_mul, abs_of_pos hσL] at h1
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hσL
        linarith) u.2 hnu
    calc _ ≤ _ := this
      _ = κ := by field_simp
  have hy : |polyFun (fun i => normStepY W i ζ) n (u : ℝ)| ≤ κ := by
    have := abs_polyFun_le_of_partial (a := fun i => normStepY W i ζ) (n := n) (M := M)
      (B := κ * √(n : ℝ)) (fun j hj => by
        have h1 := hR' j hj
        have e := Lsum_Rstep_eq_mul W j ζ
        rw [e, abs_mul, abs_of_pos hσR] at h1
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hσR
        linarith) u.2 hnu
    calc _ ≤ _ := this
      _ = κ := by field_simp
  have : dist (polyDiffusive W n ζ u) 0 ≤ κ := by
    rw [polyDiffusive_apply, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le hx hy
  linarith

/-- **Start segment (V4).**  For every `κ, η > 0` there is `b > 0` such that, for all large `n`,
the polygonal conditioned path stays within `κ` of `0` on `[0, 2b]` with probability `≥ 1 - η`. -/
theorem exists_start_small {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Phat W.nu Lstep 0 {ζ | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0} ≤
        ENNReal.ofReal η := by
  have hσL := sigmaL_pos W
  have hσR := sigmaR_pos W
  set CL := 2 * driftConst W.nu Lstep * persistConst (W.nu.map Lstep) with hCL
  set V := 3 * ∫ s, bound W.nu Lstep Rstep s ^ 2 ∂W.nu with hV
  set CR := rDriftConst W.nu Lstep Rstep * (2 * persistConst (W.nu.map Lstep)) with hCR
  have hCL0 : 0 ≤ CL := by
    have := driftConst_nonneg (q := W.nu) (lstep := Lstep)
    have := persistConst_pos (p := W.nu.map Lstep)
    positivity
  have hV0 : 0 ≤ V := mul_nonneg (by norm_num) (integral_nonneg fun s => sq_nonneg _)
  have hCR0 : 0 ≤ CR := by
    have := rDriftConst_nonneg (q := W.nu) (lstep := Lstep) (rstep := Rstep)
    have := persistConst_pos (p := W.nu.map Lstep)
    positivity
  set A := 2 * CL / (κ * W.sigmaL) + 12 * V / (κ ^ 2 * W.sigmaR ^ 2) + 2 * CR * 2 / (κ * W.sigmaR)
    with hA
  have hA0 : 0 ≤ A := by positivity
  set s := min 1 (η / (A + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsA : s * (A + 1) ≤ η := by
    have := min_le_right 1 (η / (A + 1))
    rw [← hs] at this
    calc s * (A + 1) ≤ η / (A + 1) * (A + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = η := by field_simp
  refine ⟨s ^ 2, by positivity, ⌈1 / s ^ 2⌉₊ + 1, fun n hn => ?_⟩
  set b := s ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hn1 : 1 / b + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (1 / b)
    have h2 : ((⌈1 / b⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hnpos : 0 < n := by
    have : 0 < 1 / b := by positivity
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hbn : 1 ≤ b * n := by
    have : 1 / b ≤ n := by linarith
    rw [div_le_iff₀ hb0] at this; linarith
  have hPL := startL_bound W hκ hb0 hnpos hbn
  have hPR := startR_bound W hκ hb0 hnpos hbn
  have h3b : √(3 * b) ≤ 2 * s := by
    have : 3 * b ≤ (2 * s) ^ 2 := by rw [hb]; nlinarith [sq_nonneg s]
    calc √(3 * b) ≤ √((2 * s) ^ 2) := Real.sqrt_le_sqrt this
      _ = 2 * s := Real.sqrt_sq (by positivity)
  have hsb : b ≤ s := by rw [hb]; nlinarith
  have hfin : (Phat W.nu Lstep 0 {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧
      κ < dist (polyDiffusive W n ζ u) 0}).toReal ≤ η := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (start_subset W (κ := κ) hb0 hnpos hbn))).trans ?_
    have hu := measureReal_union_le (μ := Phat W.nu Lstep 0)
      {ζ : ℕ → Step | ∃ j ≤ ⌊2 * b * n⌋₊ + 1, κ * W.sigmaL * √(n : ℝ) < |((Lsum Lstep j ζ : ℤ) : ℝ)|}
      {ζ : ℕ → Step | ∃ j ≤ ⌊2 * b * n⌋₊ + 1, κ * W.sigmaR * √(n : ℝ) < |((Lsum Rstep j ζ : ℤ) : ℝ)|}
    simp only [Measure.real] at hu
    refine hu.trans ?_
    have e1 : CL * √(3 * b) / (κ * W.sigmaL) ≤ 2 * CL / (κ * W.sigmaL) * s := by
      calc CL * √(3 * b) / (κ * W.sigmaL) ≤ CL * (2 * s) / (κ * W.sigmaL) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3b hCL0) (by positivity)
        _ = _ := by ring
    have e2 : 12 * V / (κ ^ 2 * W.sigmaR ^ 2) * b ≤ 12 * V / (κ ^ 2 * W.sigmaR ^ 2) * s :=
      mul_le_mul_of_nonneg_left hsb (by positivity)
    have e3 : 2 * CR * √(3 * b) / (κ * W.sigmaR) ≤ 2 * CR * 2 / (κ * W.sigmaR) * s := by
      calc 2 * CR * √(3 * b) / (κ * W.sigmaR) ≤ 2 * CR * (2 * s) / (κ * W.sigmaR) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3b (by positivity)) (by positivity)
        _ = _ := by ring
    have : A * s ≤ η := by nlinarith
    rw [hA] at this
    nlinarith
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 hfin

/-- **K5 + F1:** `P̂₀[L̂_m < x₀] ≤ U(x₀) P[T > m] ≤ (x₀ + 1) C₀ / √(m+1)`. -/
theorem Phat_lev_lt_le (m x₀ : ℕ) :
    (Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀}).toReal ≤
      ((x₀ : ℝ) + 1) * persistConst (W.nu.map Lstep) / √((m : ℝ) + 1) := by
  have hsub : {ζ : ℕ → Step | lev Lstep 0 m ζ < x₀} ⊆ {ζ | Lsum Lstep m ζ < x₀} := by
    intro ζ hζ
    simp only [Set.mem_ofPred_eq, lev] at hζ ⊢
    have := Int.self_le_toNat ((0 : ℕ) + Lsum Lstep m ζ)
    push_cast at this
    omega
  have h1 := (measure_mono hsub).trans (Phat_zero_level_lt_le (q := W.nu) (lstep := Lstep) m x₀)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one (one_le_renewalU _)),
    iidLaw_nonneg_real] at h2
  refine h2.trans ?_
  have hU := renewalU_le (p := W.nu.map Lstep) x₀
  have hp := persistProb_le (p := W.nu.map Lstep) m
  have hp0 := persistProb_nonneg (p := W.nu.map Lstep) m
  calc renewalU (W.nu.map Lstep) x₀ * persistProb (W.nu.map Lstep) m
      ≤ ((x₀ : ℝ) + 1) * (persistConst (W.nu.map Lstep) / √((m : ℝ) + 1)) :=
        mul_le_mul hU hp hp0 (by positivity)
    _ = _ := by ring

/-- The knot `m / n` as a nonnegative real. -/
def polyKnot (n m : ℕ) : ℝ≥0 := ((m : ℝ) / n).toNNReal

theorem coe_polyKnot (n m : ℕ) : ((polyKnot n m : ℝ≥0) : ℝ) = (m : ℝ) / n :=
  Real.coe_toNNReal _ (by positivity)

theorem polyWalk_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (ζ : ℕ → Step) {u : ℝ≥0}
    (hu : polyKnot n m ≤ u) :
    polyWalk (normStepX W) (normStepY W) n (shiftN m ζ) (u - polyKnot n m) =
      polyWalk (normStepX W) (normStepY W) n ζ u - polyWalk (normStepX W) (normStepY W) n ζ (polyKnot n m) := by
  have hc : ((u - polyKnot n m : ℝ≥0) : ℝ) = (u : ℝ) - (m : ℝ) / n := by
    rw [NNReal.coe_sub hu, coe_polyKnot]
  have h0 : (0 : ℝ) ≤ ((u - polyKnot n m : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hu' : ((u - polyKnot n m : ℝ≥0) : ℝ) + (m : ℝ) / n = u := by rw [hc]; ring
  rw [polyWalk_apply, polyWalk_apply, polyWalk_apply, Prod.mk_sub_mk, Prod.mk.injEq, coe_polyKnot]
  constructor
  · have := polyFun_shift (fun i => normStepX W i ζ) hn m h0
    simpa [hu', shiftN, normStepX] using this
  · have := polyFun_shift (fun i => normStepY W i ζ) hn m h0
    simpa [hu', shiftN, normStepY] using this

theorem dist_polyWalk_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (ζ : ℕ → Step) {s t : ℝ≥0}
    (hs : polyKnot n m ≤ s) (ht : polyKnot n m ≤ t) :
    dist (polyWalk (normStepX W) (normStepY W) n (shiftN m ζ) (t - polyKnot n m))
        (polyWalk (normStepX W) (normStepY W) n (shiftN m ζ) (s - polyKnot n m)) =
      dist (polyWalk (normStepX W) (normStepY W) n ζ t) (polyWalk (normStepX W) (normStepY W) n ζ s) := by
  rw [polyWalk_shift W hn m ζ hs, polyWalk_shift W hn m ζ ht, dist_sub_right]

theorem polyOsc_subset {n : ℕ} (hn : 0 < n) {N : ℕ} {δ ε κ b : ℝ} (hκ : 2 * κ < ε)
    (hδb : δ ≤ b) (m : ℕ) (hm : (m : ℝ) ≤ b * n) (x₀ : ℕ) :
    polyOsc (normStepX W) (normStepY W) n N δ ε ⊆
      ({ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0} ∪
        {ζ | lev Lstep 0 m ζ < x₀}) ∪
      ({ζ | x₀ ≤ lev Lstep 0 m ζ} ∩ shiftN m ⁻¹' polyOsc (normStepX W) (normStepY W) n N δ ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rintro ζ ⟨s, t, hs, ht, hd, hlt⟩
  by_cases hS : ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧ κ < dist (polyDiffusive W n ζ u) 0
  · exact Or.inl (Or.inl hS)
  push Not at hS
  by_cases hE : x₀ ≤ lev Lstep 0 m ζ
  swap
  · exact Or.inl (Or.inr (not_le.1 hE))
  right
  refine ⟨hE, ?_⟩
  -- one of the times exceeds `2b`
  have hbig : 2 * b < (s : ℝ) ∨ 2 * b < (t : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 := hS s hcon.1
    have h2 := hS t hcon.2
    have : dist (polyDiffusive W n ζ t) (polyDiffusive W n ζ s) ≤ 2 * κ := by
      calc _ ≤ dist (polyDiffusive W n ζ t) 0 + dist 0 (polyDiffusive W n ζ s) := dist_triangle _ _ _
        _ ≤ κ + κ := by rw [dist_comm 0]; exact add_le_add h2 h1
        _ = 2 * κ := by ring
    have h3 : polyWalk (normStepX W) (normStepY W) n ζ t = polyDiffusive W n ζ t := rfl
    have h4 : polyWalk (normStepX W) (normStepY W) n ζ s = polyDiffusive W n ζ s := rfl
    rw [h3, h4] at hlt
    linarith
  have hdd : |(s : ℝ) - t| ≤ δ := by
    have := hd
    rwa [NNReal.dist_eq] at this
  have hb0 : (0 : ℝ) ≤ b := by
    rcases hbig with h | h <;> nlinarith [s.2, t.2]
  have hknot : ((polyKnot n m : ℝ≥0) : ℝ) ≤ b := by
    rw [coe_polyKnot, div_le_iff₀ hnpos]; linarith
  have hsb : polyKnot n m ≤ s := by
    rw [← NNReal.coe_le_coe]
    rcases hbig with h | h
    · linarith
    · have := abs_le.1 hdd; linarith [this.1, this.2]
  have htb : polyKnot n m ≤ t := by
    rw [← NNReal.coe_le_coe]
    rcases hbig with h | h
    · have := abs_le.1 hdd; linarith [this.1, this.2]
    · linarith
  refine ⟨s - polyKnot n m, t - polyKnot n m, ?_, ?_, ?_, ?_⟩
  · have : (((s - polyKnot n m : ℝ≥0)) : ℝ) ≤ s := by
      rw [NNReal.coe_sub hsb]; have := NNReal.coe_nonneg (polyKnot n m); linarith
    exact_mod_cast this.trans (by exact_mod_cast hs)
  · have : (((t - polyKnot n m : ℝ≥0)) : ℝ) ≤ t := by
      rw [NNReal.coe_sub htb]; have := NNReal.coe_nonneg (polyKnot n m); linarith
    exact_mod_cast this.trans (by exact_mod_cast ht)
  · rw [NNReal.dist_eq, NNReal.coe_sub hsb, NNReal.coe_sub htb]
    have : (s : ℝ) - polyKnot n m - ((t : ℝ) - polyKnot n m) = (s : ℝ) - t := by ring
    rw [this]; exact hdd
  · rw [dist_polyWalk_shift W hn m ζ hsb htb]
    exact hlt

theorem Phat_lev_lt_small {a b η : ℝ} (hb : 0 < b) (hη : 0 < η) {n : ℕ} (hn : 0 < n)
    (ha : a * persistConst (W.nu.map Lstep) / √b = η / 2) (ha0 : 0 ≤ a)
    (hnb : (4 * persistConst (W.nu.map Lstep) / η) ^ 2 ≤ b * n) :
    (Phat W.nu Lstep 0 {ζ | lev Lstep 0 ⌊b * n⌋₊ ζ < ⌈a * √(n : ℝ)⌉₊}).toReal ≤ η := by
  have hC := persistConst_pos (p := W.nu.map Lstep)
  set C := persistConst (W.nu.map Lstep)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  refine (Phat_lev_lt_le W ⌊b * n⌋₊ ⌈a * √(n : ℝ)⌉₊).trans ?_
  have h1 : ((⌈a * √(n : ℝ)⌉₊ : ℕ) : ℝ) < a * √(n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : b * n ≤ ((⌊b * n⌋₊ : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one (b * n)).le
  have hsq : √(b * n) ≤ √(((⌊b * n⌋₊ : ℕ) : ℝ) + 1) := Real.sqrt_le_sqrt h2
  have hsq0 : 0 < √(b * n) := Real.sqrt_pos.2 (by positivity)
  have hbnsq : √(b * n) = √b * √(n : ℝ) := Real.sqrt_mul hb.le _
  calc (((⌈a * √(n : ℝ)⌉₊ : ℕ) : ℝ) + 1) * C / √(((⌊b * n⌋₊ : ℕ) : ℝ) + 1)
      ≤ (a * √(n : ℝ) + 2) * C / √(b * n) := by
        refine div_le_div₀ (by positivity) ?_ hsq0 hsq
        exact mul_le_mul_of_nonneg_right (by linarith) hC.le
    _ = a * C / √b + 2 * C / √(b * n) := by
        rw [hbnsq]; field_simp
    _ ≤ η / 2 + η / 2 := by
        rw [ha]
        have : 2 * C / √(b * n) ≤ η / 2 := by
          rw [div_le_iff₀ hsq0]
          have h3 : 4 * C / η ≤ √(b * n) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C / η)]
            exact Real.sqrt_le_sqrt hnb
          rw [div_le_iff₀ hη] at h3
          nlinarith
        linarith
    _ = η := by ring

theorem measurable_lev_set (x₀ m : ℕ) :
    MeasurableSet {ζ : ℕ → Step | x₀ ≤ lev Lstep 0 m ζ} :=
  (measurable_lev (lstep := Lstep) 0 m) measurableSet_Ici

theorem depsBelow_lev_set (x₀ m : ℕ) : DepsBelow m {ζ : ℕ → Step | x₀ ≤ lev Lstep 0 m ζ} := by
  intro ω ω' h
  simp only [Set.mem_ofPred_eq, lev_congr h]

/-- **V4, oscillation of the conditioned polygon from `0` (eventually in `n`).** -/
theorem exists_delta_polyOsc_Phat0_eventually (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η := by
  have hC := persistConst_pos (p := W.nu.map Lstep)
  set C := persistConst (W.nu.map Lstep) with hCdef
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨b, hb, n₁, hst⟩ := exists_start_small W (κ := ε / 4) (by positivity) hη3
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  set a : ℝ := η / 3 / 2 * √b / C with ha
  have ha0 : 0 < a := by positivity
  have haC : a * C / √b = (η / 3) / 2 := by rw [ha]; field_simp
  obtain ⟨δ₁, hδ₁, hosc⟩ := exists_delta_osc_Phat W ha0 N hε hη3
  refine ⟨min δ₁ b, lt_min hδ₁ hb, max n₁ (⌈(4 * C / (η / 3)) ^ 2 / b⌉₊ + 1), fun n hn => ?_⟩
  have hn1 : n ≥ n₁ := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ ⌈(4 * C / (η / 3)) ^ 2 / b⌉₊ + 1 := le_trans (le_max_right _ _) hn
  have hnpos : 0 < n := by omega
  have hnb : (4 * C / (η / 3)) ^ 2 ≤ b * n := by
    have h1 := Nat.le_ceil ((4 * C / (η / 3)) ^ 2 / b)
    have h2 : ((⌈(4 * C / (η / 3)) ^ 2 / b⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have h3 : (4 * C / (η / 3)) ^ 2 / b ≤ n := h1.trans h2
    rw [div_le_iff₀ hb] at h3; linarith
  set m := ⌊b * n⌋₊ with hm
  set x₀ := ⌈a * √(n : ℝ)⌉₊ with hx₀
  have hmle : (m : ℝ) ≤ b * n := Nat.floor_le (by positivity)
  have hsub := polyOsc_subset W hnpos (N := N) (δ := min δ₁ b) (ε := ε) (κ := ε / 4) (b := b)
    (by linarith) (min_le_right _ _) m hmle x₀
  have hA := hst n hn1
  have hB : Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀} ≤ ENNReal.ofReal (η / 3) := by
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη3.le).2 ?_
    exact Phat_lev_lt_small W hb hη3 hnpos haC ha0.le hnb
  have hCc : Phat W.nu Lstep 0 ({ζ | x₀ ≤ lev Lstep 0 m ζ} ∩
      shiftN m ⁻¹' polyOsc (normStepX W) (normStepY W) n N (min δ₁ b) ε) ≤ ENNReal.ofReal (η / 3) := by
    refine Phat_inter_shift_le 0 m x₀ (measurable_lev_set x₀ m) (depsBelow_lev_set x₀ m)
      (fun ω hω => hω) ?_ ?_
    · exact measurableSet_of_depsBelow (depsBelow_polyOsc W n N _ _)
    · intro y hy
      refine le_trans (measure_mono (polyOsc_mono (min_le_left δ₁ b))) (hosc n y ?_)
      have : a * √(n : ℝ) ≤ x₀ := Nat.le_ceil _
      exact this.trans (by exact_mod_cast hy)
  calc Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N (min δ₁ b) ε)
      ≤ _ := measure_mono hsub
    _ ≤ Phat W.nu Lstep 0 ({ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧
          ε / 4 < dist (polyDiffusive W n ζ u) 0} ∪ {ζ | lev Lstep 0 m ζ < x₀}) +
        Phat W.nu Lstep 0 ({ζ | x₀ ≤ lev Lstep 0 m ζ} ∩
          shiftN m ⁻¹' polyOsc (normStepX W) (normStepY W) n N (min δ₁ b) ε) :=
        measure_union_le _ _
    _ ≤ (Phat W.nu Lstep 0 {ζ : ℕ → Step | ∃ u : ℝ≥0, (u : ℝ) ≤ 2 * b ∧
          ε / 4 < dist (polyDiffusive W n ζ u) 0} + Phat W.nu Lstep 0 {ζ | lev Lstep 0 m ζ < x₀}) +
        Phat W.nu Lstep 0 ({ζ | x₀ ≤ lev Lstep 0 m ζ} ∩
          shiftN m ⁻¹' polyOsc (normStepX W) (normStepY W) n N (min δ₁ b) ε) :=
        add_le_add_left (measure_union_le _ _) _
    _ ≤ (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add hA hB) hCc
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
        congr 1; ring

/-- **V4, oscillation of the conditioned polygon from `0`, uniformly in all `n`.** -/
theorem exists_delta_polyOsc_Phat0 (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η := by
  obtain ⟨δ0, hδ0, n0, hn0⟩ := exists_delta_polyOsc_Phat0_eventually W N hε hη
  have hsingle : ∀ n : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η := by
    intro n
    obtain ⟨d, hd, hPd⟩ := exists_delta_polyOsc_single (P := Phat W.nu Lstep 0)
      (X := normStepX W) (Y := normStepY W) (measurable_normStepX W) (measurable_normStepY W)
      n N hε hη
    filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
    exact (measure_mono (polyOsc_mono hδ.2.le)).trans hPd
  have hfin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range n0,
      Phat W.nu Lstep 0 (polyOsc (normStepX W) (normStepY W) n N δ ε) ≤ ENNReal.ofReal η :=
    (Filter.eventually_all_finset _).2 fun n _ ↦ hsingle n
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ := (hfin.and ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 δ0 from
    Ioo_mem_nhdsGT hδ0).and self_mem_nhdsWithin)).exists
  refine ⟨δ, hδ3, fun n ↦ ?_⟩
  by_cases hn : n < n0
  · exact hδ1 n (Finset.mem_range.2 hn)
  · exact (measure_mono (polyOsc_mono hδ2.2.le)).trans (hn0 n (not_lt.1 hn))

/-- **V4: tightness of the polygonal conditioned path in `C(ℝ≥0, ℝ × ℝ)`.** -/
theorem isTightMeasureSet_polyDiffusive_Phat :
    IsTightMeasureSet {μ | ∃ n : ℕ, μ = (Phat W.nu Lstep 0).map (polyDiffusive W n)} :=
  isTightMeasureSet_of_osc (P := Phat W.nu Lstep 0) (fun n ↦ polyDiffusive W n)
    (measurable_polyDiffusive W) (fun n ω ↦ polyDiffusive_zero W n ω)
    fun N _ _ hε hη ↦ exists_delta_polyOsc_Phat0 W N hε hη

end BipolarBusemann.Internal.Walk
