/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A lower-deviation bound for martingales

Abstract core of the direct route to Lemma 3.12 (design `fluctuation-design.md` §4, Step 3).
For a martingale difference sequence `ξ j` (`ℱ (j+1)`-measurable, `E[ξ j | ℱ j] = 0`) with
conditional variance `≤ V`, `(2+η)`-moment `≤ C`, and quadratic variation `∑_{j<n} E ξ_j² ≥ v n`,
we prove `P(∑_{j<n} ξ_j ≤ -c √n) ≥ p` for all large `n`
(`martingale_lower_deviation`, and `martingale_lower_deviation_of_integral_moment` which only
uses the unconditional bound `E |ξ j|^(2+η) ≤ C`).

Route: clamp at `t = √n` and recentre (`recentred`), the clamping error is `o(√n)` in `L¹` by the
moment bound, the recentred sum has second moment `≥ v n/4` and fourth moment `≤ C' n²`
(`integral_partialSum_pow4_le`), and an elementary anticoncentration argument
(`anticoncentration`: `E|M| ≥ c √n` from `E M² ≥ a n`, `E M⁴ ≤ D n²`, then a Paley–Zygmund type
estimate for `M⁻`) gives the bound for the recentred sum, transferred to `ξ` by Markov
(`transfer_lower_deviation`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

universe u

namespace BipolarBusemann.Infrastructure.Probability

section Bm

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Bounded a.e. and a.e.-strongly measurable. -/
def Bm (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ K, ∀ᵐ ω ∂μ, |f ω| ≤ K

theorem Bm.integrable [IsFiniteMeasure μ] {f : Ω → ℝ} (h : Bm μ f) : Integrable f μ := by
  obtain ⟨hm, K, hK⟩ := h
  exact Integrable.of_bound hm K (by simpa [Real.norm_eq_abs] using hK)

theorem Bm.add {f g : Ω → ℝ} (hf : Bm μ f) (hg : Bm μ g) : Bm μ (fun ω => f ω + g ω) := by
  obtain ⟨hf1, K, hK⟩ := hf
  obtain ⟨hg1, L, hL⟩ := hg
  refine ⟨hf1.add hg1, K + L, ?_⟩
  filter_upwards [hK, hL] with ω h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem Bm.sub {f g : Ω → ℝ} (hf : Bm μ f) (hg : Bm μ g) : Bm μ (fun ω => f ω - g ω) := by
  obtain ⟨hf1, K, hK⟩ := hf
  obtain ⟨hg1, L, hL⟩ := hg
  refine ⟨hf1.sub hg1, K + L, ?_⟩
  filter_upwards [hK, hL] with ω h1 h2
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem Bm.mul {f g : Ω → ℝ} (hf : Bm μ f) (hg : Bm μ g) : Bm μ (fun ω => f ω * g ω) := by
  obtain ⟨hf1, K, hK⟩ := hf
  obtain ⟨hg1, L, hL⟩ := hg
  refine ⟨hf1.mul hg1, K * L, ?_⟩
  filter_upwards [hK, hL] with ω h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem Bm.const (c : ℝ) : Bm μ (fun _ : Ω => c) :=
  ⟨aestronglyMeasurable_const, |c|, ae_of_all _ fun _ => le_rfl⟩

theorem Bm.pow {f : Ω → ℝ} (hf : Bm μ f) (k : ℕ) : Bm μ (fun ω => f ω ^ k) := by
  obtain ⟨hf1, K, hK⟩ := hf
  refine ⟨hf1.pow k, K ^ k, ?_⟩
  filter_upwards [hK] with ω h1
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 k

theorem Bm.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, Bm μ (f i)) :
    Bm μ (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bm.const (μ := μ) (0 : ℝ)
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a).add ih

theorem Bm.of_stronglyMeasurable {m : MeasurableSpace Ω} (hm : m ≤ m0) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) {K : ℝ} (hK : ∀ᵐ ω ∂μ, |f ω| ≤ K) : Bm μ f :=
  ⟨(hf.mono hm).aestronglyMeasurable, K, hK⟩

end Bm

section Transfer

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A bounded `m`-measurable factor passes through conditional expectation. -/
theorem integral_mul_condExp {m : MeasurableSpace Ω} (hm : m ≤ m0) {Z g : Ω → ℝ}
    (hZ : StronglyMeasurable[m] Z) (hZb : ∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) (hg : Integrable g μ) :
    ∫ ω, Z ω * g ω ∂μ = ∫ ω, Z ω * (μ[g | m]) ω ∂μ := by
  obtain ⟨K, hK⟩ := hZb
  have hZg : Integrable (Z * g) μ := by
    refine hg.bdd_mul (c := K) (hZ.mono hm).aestronglyMeasurable ?_
    filter_upwards [hK] with ω h
    simpa [Real.norm_eq_abs] using h
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ hZg hg
  calc ∫ ω, Z ω * g ω ∂μ = ∫ ω, (μ[Z * g | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, Z ω * (μ[g | m]) ω ∂μ := integral_congr_ae (by filter_upwards [h1] with ω h; simpa using h)

end Transfer

section Anticoncentration

theorem anticoncentration {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Ω → ℝ) (hM : Measurable M) (h1 : Integrable M μ)
    (h2 : Integrable (fun ω => M ω ^ 2) μ) (h4 : Integrable (fun ω => M ω ^ 4) μ)
    {s α β D δ : ℝ} (hs : 0 < s) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hD : D ≤ α * δ ^ 2 / 2)
    (hmean : ∫ ω, M ω ∂μ = 0) (hlow : α * s ^ 2 ≤ ∫ ω, M ω ^ 2 ∂μ)
    (hup : ∫ ω, M ω ^ 2 ∂μ ≤ β * s ^ 2) (h4b : ∫ ω, M ω ^ 4 ∂μ ≤ D * s ^ 4) :
    α ^ 2 / (64 * δ ^ 2 * β) ≤ μ.real {ω | M ω ≤ -(α / (8 * δ)) * s} := by
  have habs : Integrable (fun ω => |M ω|) μ := h1.abs
  -- Step 1: E|M| ≥ α s / (2 δ)
  have hI : α * s / (2 * δ) ≤ ∫ ω, |M ω| ∂μ := by
    have hpt : ∀ ω, M ω ^ 2 ≤ (δ * s) * |M ω| + (1 / (δ * s) ^ 2) * M ω ^ 4 := by
      intro ω
      have ha : 0 < δ * s := mul_pos hδ hs
      rcases le_total |M ω| (δ * s) with h | h
      · have : M ω ^ 2 ≤ (δ * s) * |M ω| := by
          rw [← sq_abs (M ω), sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
        have : 0 ≤ (1 / (δ * s) ^ 2) * M ω ^ 4 := by positivity
        linarith
      · have h0 : 0 ≤ (δ * s) * |M ω| := by positivity
        have : M ω ^ 2 ≤ (1 / (δ * s) ^ 2) * M ω ^ 4 := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          have : M ω ^ 4 = (|M ω| ^ 2) ^ 2 := by rw [sq_abs]; ring
          have h3 : (δ * s) ^ 2 ≤ |M ω| ^ 2 := by gcongr
          nlinarith [sq_nonneg (M ω), sq_abs (M ω)]
        linarith
    have hint : ∫ ω, M ω ^ 2 ∂μ ≤ ∫ ω, ((δ * s) * |M ω| + (1 / (δ * s) ^ 2) * M ω ^ 4) ∂μ :=
      integral_mono h2 ((habs.const_mul (δ * s)).add (h4.const_mul (1 / (δ * s) ^ 2))) hpt
    rw [integral_add (habs.const_mul _) (h4.const_mul _), integral_const_mul, integral_const_mul] at hint
    have h4c : (1 / (δ * s) ^ 2) * ∫ ω, M ω ^ 4 ∂μ ≤ α * s ^ 2 / 2 := by
      calc (1 / (δ * s) ^ 2) * ∫ ω, M ω ^ 4 ∂μ ≤ (1 / (δ * s) ^ 2) * (D * s ^ 4) :=
            mul_le_mul_of_nonneg_left h4b (by positivity)
        _ = D / δ ^ 2 * s ^ 2 := by field_simp
        _ ≤ α * s ^ 2 / 2 := by
            have : D / δ ^ 2 ≤ α / 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            nlinarith [sq_nonneg s]
    have : α * s ^ 2 / 2 ≤ δ * s * ∫ ω, |M ω| ∂μ := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Step 2
  set γ := α / (4 * δ) with hγ
  have hγpos : 0 < γ := by positivity
  set c := γ / 2 with hc
  have hcpos : 0 < c := by positivity
  set g : Ω → ℝ := fun ω => (|M ω| - M ω) / 2 with hg
  have hgint : Integrable g μ := (habs.sub h1).div_const 2
  have hgI : γ * s ≤ ∫ ω, g ω ∂μ := by
    have : ∫ ω, g ω ∂μ = (∫ ω, |M ω| ∂μ) / 2 := by
      simp only [hg]
      rw [integral_div, integral_sub habs h1, hmean]; ring
    rw [this]
    have : γ * s = (α * s / (2 * δ)) / 2 := by rw [hγ]; field_simp; ring
    rw [this]; linarith
  -- Step 3
  set lam := γ / (2 * β * s) with hlam
  have hlampos : 0 < lam := by positivity
  set A : Set Ω := {ω | M ω ≤ -c * s} with hA
  have hAm : MeasurableSet A := measurableSet_le hM measurable_const
  have hpt : ∀ ω, g ω ≤ c * s + lam / 2 * M ω ^ 2 + A.indicator (fun _ => 1 / (2 * lam)) ω := by
    intro ω
    have hq : 0 ≤ lam / 2 * M ω ^ 2 := by positivity
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hm : M ω ≤ -c * s := hω
      have hneg : M ω ≤ 0 := by nlinarith [mul_pos hcpos hs]
      have hg' : g ω = |M ω| := by
        simp only [hg]; rw [abs_of_nonpos hneg]; ring
      rw [hg']
      have key : |M ω| ≤ lam / 2 * M ω ^ 2 + 1 / (2 * lam) := by
        have : lam / 2 * M ω ^ 2 + 1 / (2 * lam) - |M ω| = (lam * |M ω| - 1) ^ 2 / (2 * lam) := by
          field_simp; rw [← sq_abs (M ω)]; ring
        have h0 : 0 ≤ (lam * |M ω| - 1) ^ 2 / (2 * lam) := by positivity
        linarith
      nlinarith [mul_pos hcpos hs]
    · rw [Set.indicator_of_notMem hω]
      have hm : -c * s < M ω := not_le.mp hω
      have : g ω ≤ c * s := by
        simp only [hg]
        rcases le_total 0 (M ω) with h | h
        · rw [abs_of_nonneg h]; nlinarith [mul_pos hcpos hs]
        · rw [abs_of_nonpos h]; nlinarith
      linarith
  have hind : Integrable (A.indicator (fun _ => 1 / (2 * lam))) μ :=
    (integrable_const _).indicator hAm
  have hint : ∫ ω, g ω ∂μ ≤ ∫ ω, (c * s + lam / 2 * M ω ^ 2
      + A.indicator (fun _ => 1 / (2 * lam)) ω) ∂μ :=
    integral_mono hgint
      (((integrable_const (c * s)).add (h2.const_mul (lam / 2))).add hind) hpt
  have hint1 : Integrable (fun ω => c * s + lam / 2 * M ω ^ 2) μ :=
    (integrable_const (c * s)).add (h2.const_mul (lam / 2))
  have e1 : ∫ ω, (c * s + lam / 2 * M ω ^ 2 + A.indicator (fun _ => 1 / (2 * lam)) ω) ∂μ
      = (∫ ω, (c * s + lam / 2 * M ω ^ 2) ∂μ) + ∫ ω, A.indicator (fun _ => 1 / (2 * lam)) ω ∂μ :=
    integral_add hint1 hind
  have e2 : ∫ ω, (c * s + lam / 2 * M ω ^ 2) ∂μ = c * s + lam / 2 * ∫ ω, M ω ^ 2 ∂μ := by
    rw [integral_add (integrable_const _) (h2.const_mul _), integral_const,
      integral_const_mul]
    simp
  have e3 : ∫ ω, A.indicator (fun _ => 1 / (2 * lam)) ω ∂μ = μ.real A * (1 / (2 * lam)) := by
    rw [integral_indicator_const _ hAm]; simp
  rw [e1, e2, e3] at hint
  have hlb : lam / 2 * ∫ ω, M ω ^ 2 ∂μ ≤ lam / 2 * (β * s ^ 2) :=
    mul_le_mul_of_nonneg_left hup (by positivity)
  have hlams : lam * (β * s) = γ / 2 := by rw [hlam]; field_simp
  have hAeq : A = {ω | M ω ≤ -(α / (8 * δ)) * s} := by
    rw [hA]; congr 2; rw [hc, hγ]; ring_nf
  rw [← hAeq]
  have hfin : γ * s / 4 ≤ μ.real A * (1 / (2 * lam)) := by
    have : lam / 2 * (β * s ^ 2) = γ * s / 4 := by
      have : lam / 2 * (β * s ^ 2) = lam * (β * s) * s / 2 := by ring
      rw [this, hlams]; ring
    have hcs : c * s = γ * s / 2 := by rw [hc]; ring
    linarith
  have hfin2 : lam * γ * s / 2 ≤ μ.real A := by
    have : μ.real A * (1 / (2 * lam)) = μ.real A / (2 * lam) := by ring
    rw [this, le_div_iff₀ (by positivity)] at hfin
    nlinarith
  have : α ^ 2 / (64 * δ ^ 2 * β) = lam * γ * s / 2 := by
    rw [hlam, hγ]; field_simp; ring
  rw [this]; exact hfin2

end Anticoncentration

section Core

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The partial sum `ζ 0 + ⋯ + ζ (n-1)`. -/
def partialSum (ζ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, ζ i ω

theorem partialSum_succ (ζ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum ζ (n + 1) ω = partialSum ζ n ω + ζ n ω := by
  simp [partialSum, Finset.sum_range_succ]

variable (ℱ : Filtration ℕ m0) {ζ : ℕ → Ω → ℝ} {V B : ℝ}

theorem stronglyMeasurable_partialSum (hζm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (partialSum ζ n) := by
  unfold partialSum
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  exact (hζm i).mono (ℱ.mono (Finset.mem_range.1 hi))

theorem bm_zeta (hζm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j))
    (hζb : ∀ j, ∀ᵐ ω ∂μ, |ζ j ω| ≤ B) (j : ℕ) : Bm μ (ζ j) :=
  Bm.of_stronglyMeasurable (ℱ.le _) (hζm j) (hζb j)

theorem bm_partialSum (hζm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j))
    (hζb : ∀ j, ∀ᵐ ω ∂μ, |ζ j ω| ≤ B) (n : ℕ) : Bm μ (partialSum ζ n) :=
  Bm.sum _ fun i => bm_zeta ℱ hζm hζb i

theorem pointwise_fourth (x z B : ℝ) (hz : |z| ≤ B) :
    (x + z) ^ 4 ≤ x ^ 4 + 4 * (x ^ 3 * z) + (8 * x ^ 2 + 3 * B ^ 2) * z ^ 2 := by
  have hz2 : z ^ 2 ≤ B ^ 2 := by
    have := sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2
    exact this
  nlinarith [sq_nonneg (x * z - z ^ 2), mul_nonneg (sq_nonneg z) (sub_nonneg.2 hz2)]

variable (hζm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j))
  (hζb : ∀ j, ∀ᵐ ω ∂μ, |ζ j ω| ≤ B)
  (hmart : ∀ (j : ℕ) (Z : Ω → ℝ), StronglyMeasurable[ℱ j] Z → (∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) →
    ∫ ω, Z ω * ζ j ω ∂μ = 0)
  (hvar : ∀ (j : ℕ) (Z : Ω → ℝ), StronglyMeasurable[ℱ j] Z → (∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) →
    (∀ ω, 0 ≤ Z ω) → ∫ ω, Z ω * ζ j ω ^ 2 ∂μ ≤ V * ∫ ω, Z ω ∂μ)

include hζm hζb hmart in
theorem integral_partialSum_sq_succ (n : ℕ) :
    ∫ ω, partialSum ζ (n + 1) ω ^ 2 ∂μ
      = ∫ ω, partialSum ζ n ω ^ 2 ∂μ + ∫ ω, ζ n ω ^ 2 ∂μ := by
  have hS := bm_partialSum ℱ hζm hζb n
  have hz := bm_zeta ℱ hζm hζb n
  have h0 : ∫ ω, partialSum ζ n ω * ζ n ω ∂μ = 0 :=
    hmart n _ (stronglyMeasurable_partialSum ℱ hζm n) hS.2
  have hi1 : Integrable (fun ω => partialSum ζ n ω ^ 2) μ := (hS.pow 2).integrable
  have hi2 : Integrable (fun ω => 2 * (partialSum ζ n ω * ζ n ω)) μ :=
    ((hS.mul hz).integrable).const_mul 2
  have hi3 : Integrable (fun ω => ζ n ω ^ 2) μ := (hz.pow 2).integrable
  calc ∫ ω, partialSum ζ (n + 1) ω ^ 2 ∂μ
      = ∫ ω, (partialSum ζ n ω ^ 2 + 2 * (partialSum ζ n ω * ζ n ω) + ζ n ω ^ 2) ∂μ := by
        congr 1; ext ω; rw [partialSum_succ]; ring
    _ = _ := by
        have hA : Integrable (fun ω => partialSum ζ n ω ^ 2
            + 2 * (partialSum ζ n ω * ζ n ω)) μ := hi1.add hi2
        rw [integral_add hA hi3, integral_add hi1 hi2, integral_const_mul, h0]
        ring

include hζm hζb hmart hvar in
theorem integral_partialSum_sq_le (hV : 0 ≤ V) (n : ℕ) :
    ∫ ω, partialSum ζ n ω ^ 2 ∂μ ≤ V * n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [integral_partialSum_sq_succ ℱ hζm hζb hmart n]
    have h1 := hvar n (fun _ => 1) stronglyMeasurable_const ⟨1, ae_of_all _ fun _ => by simp⟩
      (fun _ => zero_le_one)
    simp at h1
    push_cast; linarith

include hζm hζb hmart hvar in
theorem integral_partialSum_pow4_le (hV : 0 ≤ V) (n : ℕ) :
    ∫ ω, partialSum ζ n ω ^ 4 ∂μ ≤ 4 * V ^ 2 * n ^ 2 + 3 * B ^ 2 * V * n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hS := bm_partialSum ℱ hζm hζb n
    have hz := bm_zeta ℱ hζm hζb n
    have hSm := stronglyMeasurable_partialSum ℱ hζm n
    set S := partialSum ζ n with hSdef
    have hi4 : Integrable (fun ω => S ω ^ 4) μ := (hS.pow 4).integrable
    have hi3 : Integrable (fun ω => 4 * (S ω ^ 3 * ζ n ω)) μ :=
      (((hS.pow 3).mul hz).integrable).const_mul 4
    have hW : Bm μ (fun ω => 8 * S ω ^ 2 + 3 * B ^ 2) :=
      ((Bm.const 8).mul (hS.pow 2)).add (Bm.const _)
    have hWz : Integrable (fun ω => (8 * S ω ^ 2 + 3 * B ^ 2) * ζ n ω ^ 2) μ :=
      (hW.mul (hz.pow 2)).integrable
    have hint : ∫ ω, (S ω + ζ n ω) ^ 4 ∂μ ≤
        ∫ ω, (S ω ^ 4 + 4 * (S ω ^ 3 * ζ n ω) + (8 * S ω ^ 2 + 3 * B ^ 2) * ζ n ω ^ 2) ∂μ := by
      refine integral_mono_ae ((hS.add hz).pow 4).integrable ((hi4.add hi3).add hWz) ?_
      filter_upwards [hζb n] with ω h
      exact pointwise_fourth _ _ _ h
    have hA : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * ζ n ω)) μ := hi4.add hi3
    rw [integral_add hA hWz, integral_add hi4 hi3, integral_const_mul] at hint
    have h0 : ∫ ω, S ω ^ 3 * ζ n ω ∂μ = 0 :=
      hmart n _ (hSm.pow 3) (((hS.pow 3)).2)
    have hv := hvar n (fun ω => 8 * S ω ^ 2 + 3 * B ^ 2)
      ((((hSm.pow 2).const_mul 8)).add stronglyMeasurable_const) hW.2
      (fun ω => by positivity)
    have hI : ∫ ω, (8 * S ω ^ 2 + 3 * B ^ 2) ∂μ = 8 * ∫ ω, S ω ^ 2 ∂μ + 3 * B ^ 2 := by
      rw [integral_add ((hS.pow 2).integrable.const_mul 8) (integrable_const _),
        integral_const_mul]
      simp
    have h2 : ∫ ω, S ω ^ 2 ∂μ ≤ V * n := integral_partialSum_sq_le ℱ hζm hζb hmart hvar hV n
    have hpt : ∀ ω, partialSum ζ (n + 1) ω = S ω + ζ n ω := fun ω => partialSum_succ ζ n ω
    simp only [hpt]
    rw [h0] at hint
    rw [hI] at hv
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hV]

include hζm hζb hmart in
theorem integral_partialSum_sq_eq (n : ℕ) :
    ∫ ω, partialSum ζ n ω ^ 2 ∂μ = ∑ j ∈ Finset.range n, ∫ ω, ζ j ω ^ 2 ∂μ := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [integral_partialSum_sq_succ ℱ hζm hζb hmart n, ih, Finset.sum_range_succ]

include hζm hζb hmart in
theorem integral_partialSum_eq_zero (n : ℕ) : ∫ ω, partialSum ζ n ω ∂μ = 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have h1 := hmart n (fun _ => 1) stronglyMeasurable_const ⟨1, ae_of_all _ fun _ => by simp⟩
    simp only [one_mul] at h1
    have : ∀ ω, partialSum ζ (n + 1) ω = partialSum ζ n ω + ζ n ω := partialSum_succ ζ n
    simp only [this]
    rw [integral_add (bm_partialSum ℱ hζm hζb n).integrable (bm_zeta ℱ hζm hζb n).integrable,
      ih, h1]; ring

end Core

section Truncation

/-- Clamping (winsorisation) of `x` to `[-t, t]`. -/
def clamp (t x : ℝ) : ℝ := max (-t) (min x t)

theorem continuous_clamp (t : ℝ) : Continuous (clamp t) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem abs_clamp_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |clamp t x| ≤ t := by
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem abs_clamp_le_abs {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |clamp t x| ≤ |x| := by
  unfold clamp
  rcases le_total x t with h | h
  · rcases le_total (-t) x with h' | h'
    · rw [min_eq_left h, max_eq_right h']
    · rw [min_eq_left h, max_eq_left h']
      rw [abs_neg, abs_of_nonneg ht, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]
    rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]; exact h

theorem clamp_eq_of_abs_le {t : ℝ} {x : ℝ} (h : |x| ≤ t) : clamp t x = x := by
  rw [abs_le] at h
  unfold clamp
  rw [min_eq_left h.2, max_eq_right h.1]

theorem abs_sub_clamp_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |x - clamp t x| ≤ |x| := by
  unfold clamp
  rcases le_total x t with h | h
  · rcases le_total (-t) x with h' | h'
    · rw [min_eq_left h, max_eq_right h']; simp
    · rw [min_eq_left h, max_eq_left h']
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Tail bound for the clamping error in `L¹`. -/
theorem pow_mul_abs_sub_clamp_le {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (x : ℝ) :
    t ^ (1 + η) * |x - clamp t x| ≤ |x| ^ (2 + η) := by
  by_cases h : |x| ≤ t
  · rw [clamp_eq_of_abs_le h]; simp only [sub_self, abs_zero, mul_zero]; positivity
  · push Not at h
    have hx : 0 < |x| := ht.trans h
    have h1 : t ^ (1 + η) ≤ |x| ^ (1 + η) := Real.rpow_le_rpow ht.le h.le (by linarith)
    have h2 : |x| ^ (2 + η) = |x| ^ (1 + η) * |x| := by
      rw [← Real.rpow_add_one hx.ne']; ring_nf
    rw [h2]
    exact mul_le_mul h1 (abs_sub_clamp_le ht.le x) (abs_nonneg _) (by positivity)

/-- Tail bound for the clamping error in `L²`. -/
theorem pow_mul_sq_sub_clamp_le {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (x : ℝ) :
    t ^ η * (x - clamp t x) ^ 2 ≤ |x| ^ (2 + η) := by
  by_cases h : |x| ≤ t
  · rw [clamp_eq_of_abs_le h]; simp; positivity
  · push Not at h
    have hx : 0 < |x| := ht.trans h
    have h1 : t ^ η ≤ |x| ^ η := Real.rpow_le_rpow ht.le h.le hη.le
    have h2 : |x| ^ (2 + η) = |x| ^ η * |x| ^ 2 := by
      rw [Real.rpow_add hx]; simp [mul_comm]
    have h3 : (x - clamp t x) ^ 2 ≤ |x| ^ 2 := by
      rw [← sq_abs (x - clamp t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clamp_le ht.le x) 2
    rw [h2]
    exact mul_le_mul h1 h3 (sq_nonneg _) (by positivity)

end Truncation

section Step

variable {Ω : Type*} {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f : Ω → ℝ} {t : ℝ}

/-- The clamped function. -/
def clampFn (t : ℝ) (f : Ω → ℝ) : Ω → ℝ := fun ω => clamp t (f ω)

/-- The recentred clamped function. -/
noncomputable def recentred (μ : Measure Ω) (m : MeasurableSpace Ω) (t : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => clampFn t f ω - (μ[clampFn t f | m]) ω

theorem bm_clampFn (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ) : Bm μ (clampFn t f) :=
  ⟨(continuous_clamp t).comp_aestronglyMeasurable hf, t, ae_of_all _ fun ω => abs_clamp_le ht _⟩

theorem abs_condExp_clampFn_le (hm : m ≤ m0) (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ) :
    ∀ᵐ ω ∂μ, |(μ[clampFn t f | m]) ω| ≤ t := by
  have hY := (bm_clampFn ht hf).integrable
  have h1 : μ[clampFn t f | m] ≤ᵐ[μ] μ[fun _ => t | m] :=
    condExp_mono hY (integrable_const _) (ae_of_all _ fun ω => (abs_le.1 (abs_clamp_le ht _)).2)
  have h2 : μ[fun _ => -t | m] ≤ᵐ[μ] μ[clampFn t f | m] :=
    condExp_mono (integrable_const _) hY (ae_of_all _ fun ω => (abs_le.1 (abs_clamp_le ht _)).1)
  rw [condExp_const hm] at h1 h2
  filter_upwards [h1, h2] with ω a b
  exact abs_le.2 ⟨b, a⟩

theorem bm_condExp_clampFn (hm : m ≤ m0) (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ) :
    Bm μ (μ[clampFn t f | m]) :=
  ⟨(stronglyMeasurable_condExp.mono hm).aestronglyMeasurable, t, abs_condExp_clampFn_le hm ht hf⟩

theorem bm_recentred (hm : m ≤ m0) (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ) :
    Bm μ (recentred μ m t f) :=
  (bm_clampFn ht hf).sub (bm_condExp_clampFn hm ht hf)

theorem integral_mul_recentred (hm : m ≤ m0) (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[m] Z) (hZb : ∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    ∫ ω, Z ω * recentred μ m t f ω ∂μ = 0 := by
  obtain ⟨K, hK⟩ := hZb
  have hZm := Bm.of_stronglyMeasurable hm hZ hK
  have hY := bm_clampFn ht hf
  have hM := bm_condExp_clampFn hm ht hf
  have e := integral_mul_condExp hm hZ ⟨K, hK⟩ hY.integrable
  have : ∫ ω, Z ω * recentred μ m t f ω ∂μ
      = ∫ ω, Z ω * clampFn t f ω ∂μ - ∫ ω, Z ω * (μ[clampFn t f | m]) ω ∂μ := by
    rw [← integral_sub (hZm.mul hY).integrable (hZm.mul hM).integrable]
    congr 1; ext ω; simp only [recentred]; ring
  rw [this, e, sub_self]

theorem integral_mul_recentred_sq_le (hm : m ≤ m0) (ht : 0 ≤ t) (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) {V : ℝ}
    (hV : μ[fun ω => f ω ^ 2 | m] ≤ᵐ[μ] fun _ => V)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[m] Z) (hZb : ∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K)
    (hZ0 : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Z ω * recentred μ m t f ω ^ 2 ∂μ ≤ V * ∫ ω, Z ω ∂μ := by
  obtain ⟨K, hK⟩ := hZb
  have hZm := Bm.of_stronglyMeasurable hm hZ hK
  have hY := bm_clampFn ht hf
  have hM := bm_condExp_clampFn hm ht hf
  have hR := bm_recentred hm ht hf
  -- orthogonality with Z * mm
  have hZM : Bm μ (fun ω => Z ω * (μ[clampFn t f | m]) ω) := hZm.mul hM
  have hZMm : StronglyMeasurable[m] (fun ω => Z ω * (μ[clampFn t f | m]) ω) :=
    hZ.mul stronglyMeasurable_condExp
  have horth := integral_mul_recentred hm ht hf hZMm hZM.2
  -- Y² = R² + 2 mR + m²
  have hdecomp : ∀ ω, Z ω * clampFn t f ω ^ 2 =
      Z ω * recentred μ m t f ω ^ 2
      + 2 * (Z ω * (μ[clampFn t f | m]) ω * recentred μ m t f ω)
      + Z ω * (μ[clampFn t f | m]) ω ^ 2 := by
    intro ω; simp only [recentred]; ring
  have i1 : Integrable (fun ω => Z ω * recentred μ m t f ω ^ 2) μ := (hZm.mul (hR.pow 2)).integrable
  have i2 : Integrable (fun ω => 2 * (Z ω * (μ[clampFn t f | m]) ω * recentred μ m t f ω)) μ :=
    ((hZM.mul hR).integrable).const_mul 2
  have i3 : Integrable (fun ω => Z ω * (μ[clampFn t f | m]) ω ^ 2) μ :=
    (hZm.mul (hM.pow 2)).integrable
  have hA : Integrable (fun ω => Z ω * recentred μ m t f ω ^ 2
      + 2 * (Z ω * (μ[clampFn t f | m]) ω * recentred μ m t f ω)) μ := i1.add i2
  have e1 : ∫ ω, Z ω * clampFn t f ω ^ 2 ∂μ =
      ∫ ω, Z ω * recentred μ m t f ω ^ 2 ∂μ + ∫ ω, Z ω * (μ[clampFn t f | m]) ω ^ 2 ∂μ := by
    simp_rw [hdecomp]
    rw [integral_add hA i3, integral_add i1 i2, integral_const_mul, horth]; ring
  have e2 : 0 ≤ ∫ ω, Z ω * (μ[clampFn t f | m]) ω ^ 2 ∂μ :=
    integral_nonneg fun ω => mul_nonneg (hZ0 ω) (sq_nonneg _)
  -- Z Y² ≤ Z f²
  have hZf2 : Integrable (fun ω => Z ω * f ω ^ 2) μ := by
    refine hf2.bdd_mul (c := K) (hZ.mono hm).aestronglyMeasurable ?_
    filter_upwards [hK] with ω h
    simpa [Real.norm_eq_abs] using h
  have e3 : ∫ ω, Z ω * clampFn t f ω ^ 2 ∂μ ≤ ∫ ω, Z ω * f ω ^ 2 ∂μ := by
    refine integral_mono (hZm.mul (hY.pow 2)).integrable hZf2 fun ω => ?_
    apply mul_le_mul_of_nonneg_left _ (hZ0 ω)
    rw [← sq_abs (clampFn t f ω), ← sq_abs (f ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le_abs ht _) 2
  have e4 : ∫ ω, Z ω * f ω ^ 2 ∂μ = ∫ ω, Z ω * (μ[fun ω => f ω ^ 2 | m]) ω ∂μ :=
    integral_mul_condExp hm hZ ⟨K, hK⟩ hf2
  have hcI : Integrable (fun ω => Z ω * (μ[fun ω => f ω ^ 2 | m]) ω) μ := by
    refine (integrable_condExp (f := fun ω => f ω ^ 2) (m := m) (μ := μ)).bdd_mul (c := K)
      (hZ.mono hm).aestronglyMeasurable ?_
    filter_upwards [hK] with ω h
    simpa [Real.norm_eq_abs] using h
  have e5 : ∫ ω, Z ω * (μ[fun ω => f ω ^ 2 | m]) ω ∂μ ≤ ∫ ω, Z ω * V ∂μ := by
    refine integral_mono_ae hcI ((hZm.mul (Bm.const V)).integrable) ?_
    filter_upwards [hV] with ω h
    exact mul_le_mul_of_nonneg_left h (hZ0 ω)
  have e6 : ∫ ω, Z ω * V ∂μ = V * ∫ ω, Z ω ∂μ := by
    rw [integral_mul_const]; ring
  linarith

end Step

section Tail

variable {Ω : Type*} {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f : Ω → ℝ} {t η C : ℝ}

theorem integrable_sub_clampFn (ht : 0 ≤ t) (hf : Integrable f μ) :
    Integrable (fun ω => f ω - clampFn t f ω) μ :=
  hf.sub (bm_clampFn ht hf.1).integrable

theorem tail_abs (ht : 0 < t) (hη : 0 < η) (hfη : Integrable (fun ω => |f ω| ^ (2 + η)) μ)
    (hf : Integrable f μ) (hC : ∫ ω, |f ω| ^ (2 + η) ∂μ ≤ C) :
    t ^ (1 + η) * ∫ ω, |f ω - clampFn t f ω| ∂μ ≤ C := by
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_sub_clampFn ht.le hf).abs.const_mul _) hfη fun ω => ?_).trans hC
  exact pow_mul_abs_sub_clamp_le ht hη (f ω)

theorem integrable_sub_clampFn_sq (ht : 0 ≤ t) (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    Integrable (fun ω => (f ω - clampFn t f ω) ^ 2) μ := by
  refine hf2.mono' ((integrable_sub_clampFn ht hf).1.pow 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clamp_le ht (f ω)) 2
  rw [sq_abs, sq_abs] at h
  exact h

theorem tail_sq (ht : 0 < t) (hη : 0 < η) (hfη : Integrable (fun ω => |f ω| ^ (2 + η)) μ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (hC : ∫ ω, |f ω| ^ (2 + η) ∂μ ≤ C) :
    t ^ η * ∫ ω, (f ω - clampFn t f ω) ^ 2 ∂μ ≤ C := by
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_sub_clampFn_sq ht.le hf hf2).const_mul _) hfη fun ω => ?_).trans hC
  exact pow_mul_sq_sub_clamp_le ht hη (f ω)

theorem integral_abs_condExp_clampFn_le (ht : 0 ≤ t) (hf : Integrable f μ)
    (hc : μ[f | m] =ᵐ[μ] 0) :
    ∫ ω, |(μ[clampFn t f | m]) ω| ∂μ ≤ ∫ ω, |f ω - clampFn t f ω| ∂μ := by
  have hY := (bm_clampFn ht hf.1).integrable
  have h1 := condExp_sub (m := m) hf hY
  have h2 : (fun ω => |(μ[clampFn t f | m]) ω|) =ᵐ[μ] fun ω => |(μ[f - clampFn t f | m]) ω| := by
    filter_upwards [h1, hc] with ω a b
    rw [a]; simp [b]
  rw [integral_congr_ae h2]
  exact integral_abs_condExp_le (f - clampFn t f)

theorem sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 2 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b - c), sq_nonneg (b - c)]

theorem step_sq_lower (hm : m ≤ m0) (ht : 0 < t) (hη : 0 < η)
    (hfη : Integrable (fun ω => |f ω| ^ (2 + η)) μ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (hC : ∫ ω, |f ω| ^ (2 + η) ∂μ ≤ C) (hc : μ[f | m] =ᵐ[μ] 0) :
    t ^ η * ∫ ω, f ω ^ 2 ∂μ ≤ 2 * (t ^ η * ∫ ω, recentred μ m t f ω ^ 2 ∂μ) + 8 * C := by
  have hR := bm_recentred hm ht.le hf.1
  have hM := bm_condExp_clampFn hm ht.le hf.1
  have hW2 := integrable_sub_clampFn_sq ht.le hf hf2
  have hpt : ∀ ω, f ω ^ 2 ≤ 2 * recentred μ m t f ω ^ 2 + 4 * (f ω - clampFn t f ω) ^ 2
      + 4 * (μ[clampFn t f | m]) ω ^ 2 := by
    intro ω
    have : f ω = recentred μ m t f ω + (f ω - clampFn t f ω) + (μ[clampFn t f | m]) ω := by
      simp only [recentred]; ring
    calc f ω ^ 2 = (recentred μ m t f ω + (f ω - clampFn t f ω)
          + (μ[clampFn t f | m]) ω) ^ 2 := congrArg (· ^ 2) this
      _ ≤ _ := sq_add3_le _ _ _
  have i1 := (hR.pow 2).integrable
  have i3 := (hM.pow 2).integrable
  have hint : ∫ ω, f ω ^ 2 ∂μ ≤ ∫ ω, (2 * recentred μ m t f ω ^ 2
      + 4 * (f ω - clampFn t f ω) ^ 2 + 4 * (μ[clampFn t f | m]) ω ^ 2) ∂μ :=
    integral_mono hf2 (((i1.const_mul 2).add (hW2.const_mul 4)).add (i3.const_mul 4)) hpt
  have hA : Integrable (fun ω => 2 * recentred μ m t f ω ^ 2
      + 4 * (f ω - clampFn t f ω) ^ 2) μ := (i1.const_mul 2).add (hW2.const_mul 4)
  rw [integral_add hA (i3.const_mul 4), integral_add (i1.const_mul 2) (hW2.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hw := tail_sq ht hη hfη hf hf2 hC
  -- m² ≤ t |m|
  have hm2 : ∫ ω, (μ[clampFn t f | m]) ω ^ 2 ∂μ ≤ t * ∫ ω, |(μ[clampFn t f | m]) ω| ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae i3 (hM.integrable.abs.const_mul t) ?_
    filter_upwards [abs_condExp_clampFn_le hm ht.le hf.1] with ω h
    have h' := mul_le_mul_of_nonneg_right h (abs_nonneg ((μ[clampFn t f | m]) ω))
    rw [← sq_abs, sq]
    linarith
  have hab := tail_abs ht hη hfη hf hC
  have hcc := integral_abs_condExp_clampFn_le (m := m) ht.le hf hc
  have hp : t ^ (1 + η) = t * t ^ η := by
    rw [Real.rpow_add ht, Real.rpow_one]
  have htη : 0 ≤ t ^ η := by positivity
  have hmm : t ^ η * ∫ ω, (μ[clampFn t f | m]) ω ^ 2 ∂μ ≤ C := by
    calc t ^ η * ∫ ω, (μ[clampFn t f | m]) ω ^ 2 ∂μ
        ≤ t ^ η * (t * ∫ ω, |(μ[clampFn t f | m]) ω| ∂μ) := mul_le_mul_of_nonneg_left hm2 htη
      _ = t ^ (1 + η) * ∫ ω, |(μ[clampFn t f | m]) ω| ∂μ := by rw [hp]; ring
      _ ≤ t ^ (1 + η) * ∫ ω, |f ω - clampFn t f ω| ∂μ :=
          mul_le_mul_of_nonneg_left hcc (by positivity)
      _ ≤ C := hab
  have := mul_le_mul_of_nonneg_left hint htη
  nlinarith

end Tail

section Assembly

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m0) {ξ : ℕ → Ω → ℝ} {V C η t : ℝ}

theorem integrable_of_integrable_rpow {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hη : 0 < η)
    (h : Integrable (fun ω => |f ω| ^ (2 + η)) μ) :
    Integrable f μ ∧ Integrable (fun ω => f ω ^ 2) μ := by
  have hb := h.add (integrable_const (1 : ℝ))
  have key : ∀ x : ℝ, |x| ≤ |x| ^ (2 + η) + 1 ∧ x ^ 2 ≤ |x| ^ (2 + η) + 1 := by
    intro x
    have hpos := Real.rpow_nonneg (abs_nonneg x) (2 + η)
    by_cases h1 : |x| ≤ 1
    · exact ⟨by linarith, by nlinarith [abs_nonneg x, sq_abs x]⟩
    · push Not at h1
      have a1 : |x| ^ (1 : ℝ) ≤ |x| ^ (2 + η) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      have a2 : |x| ^ (2 : ℝ) ≤ |x| ^ (2 + η) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      rw [Real.rpow_one] at a1
      rw [Real.rpow_two, sq_abs] at a2
      exact ⟨by linarith, by linarith⟩
  refine ⟨hb.mono' hf (ae_of_all _ fun ω => ?_), hb.mono' (hf.pow 2) (ae_of_all _ fun ω => ?_)⟩
  · rw [Real.norm_eq_abs]; exact (key _).1
  · rw [Real.norm_eq_abs, abs_pow, sq_abs]; exact (key _).2

variable (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (hη : 0 < η)
  (hint : ∀ j, Integrable (fun ω => |ξ j ω| ^ (2 + η)) μ)
  (hmean : ∀ j, μ[ξ j | ℱ j] =ᵐ[μ] 0)
  (hvar : ∀ j, μ[fun ω => ξ j ω ^ 2 | ℱ j] ≤ᵐ[μ] fun _ => V)
  (hmom : ∀ j, ∫ ω, |ξ j ω| ^ (2 + η) ∂μ ≤ C)

include hξ in
theorem recentred_stronglyMeasurable (ht : 0 ≤ t) (j : ℕ) :
    StronglyMeasurable[ℱ (j + 1)] (recentred μ (ℱ j) t (ξ j)) := by
  have h1 : StronglyMeasurable[ℱ (j + 1)] (clampFn t (ξ j)) :=
    (continuous_clamp t).comp_stronglyMeasurable (hξ j)
  have h2 : StronglyMeasurable[ℱ (j + 1)] (μ[clampFn t (ξ j) | ℱ j]) :=
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j))
  exact h1.sub h2

include hξ in
theorem recentred_bound (ht : 0 ≤ t) (j : ℕ) : ∀ᵐ ω ∂μ, |recentred μ (ℱ j) t (ξ j) ω| ≤ 2 * t := by
  have hξm : AEStronglyMeasurable (ξ j) μ := ((hξ j).mono (ℱ.le _)).aestronglyMeasurable
  filter_upwards [abs_condExp_clampFn_le (ℱ.le j) ht hξm] with ω h
  have := abs_clamp_le ht (ξ j ω)
  simp only [recentred, clampFn]
  calc _ ≤ |clamp t (ξ j ω)| + |(μ[clampFn t (ξ j) | ℱ j]) ω| := abs_sub _ _
    _ ≤ 2 * t := by linarith

end Assembly

section Estimates

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m0) {ξ : ℕ → Ω → ℝ} {V C η t : ℝ}

/-- The sum of the truncated, recentred increments. -/
noncomputable def truncSum (μ : Measure Ω) (ℱ : Filtration ℕ m0) (ξ : ℕ → Ω → ℝ) (t : ℝ)
    (n : ℕ) : Ω → ℝ :=
  partialSum (fun j => recentred μ (ℱ j) t (ξ j)) n

variable (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (hη : 0 < η)
  (hint : ∀ j, Integrable (fun ω => |ξ j ω| ^ (2 + η)) μ)
  (hmean : ∀ j, μ[ξ j | ℱ j] =ᵐ[μ] 0)
  (hvar : ∀ j, μ[fun ω => ξ j ω ^ 2 | ℱ j] ≤ᵐ[μ] fun _ => V)
  (hmom : ∀ j, ∫ ω, |ξ j ω| ^ (2 + η) ∂μ ≤ C)

include hξ hη hint hmean hvar hmom in
theorem truncation_estimates (hV : 0 ≤ V) (ht : 0 < t) (n : ℕ) :
    Bm μ (truncSum μ ℱ ξ t n) ∧ ∫ ω, truncSum μ ℱ ξ t n ω ∂μ = 0 ∧
    ∫ ω, truncSum μ ℱ ξ t n ω ^ 2 ∂μ ≤ V * n ∧
    ∫ ω, truncSum μ ℱ ξ t n ω ^ 4 ∂μ ≤ 4 * V ^ 2 * n ^ 2 + 3 * (2 * t) ^ 2 * V * n ∧
    t ^ η * ∑ j ∈ Finset.range n, ∫ ω, ξ j ω ^ 2 ∂μ ≤
      2 * (t ^ η * ∫ ω, truncSum μ ℱ ξ t n ω ^ 2 ∂μ) + 8 * C * n ∧
    Integrable (fun ω => |partialSum ξ n ω - truncSum μ ℱ ξ t n ω|) μ ∧
    t ^ (1 + η) * ∫ ω, |partialSum ξ n ω - truncSum μ ℱ ξ t n ω| ∂μ ≤ 2 * C * n := by
  have hξm : ∀ j, AEStronglyMeasurable (ξ j) μ := fun j => ((hξ j).mono (ℱ.le _)).aestronglyMeasurable
  have hI : ∀ j, Integrable (ξ j) μ ∧ Integrable (fun ω => ξ j ω ^ 2) μ :=
    fun j => integrable_of_integrable_rpow (hξm j) hη (hint j)
  have hζm := recentred_stronglyMeasurable (μ := μ) ℱ hξ ht.le
  have hζb := recentred_bound (μ := μ) ℱ hξ ht.le
  have hmart : ∀ (j : ℕ) (Z : Ω → ℝ), StronglyMeasurable[ℱ j] Z → (∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) →
      ∫ ω, Z ω * recentred μ (ℱ j) t (ξ j) ω ∂μ = 0 :=
    fun j Z hZ hK => integral_mul_recentred (ℱ.le j) ht.le (hξm j) hZ hK
  have hvar' : ∀ (j : ℕ) (Z : Ω → ℝ), StronglyMeasurable[ℱ j] Z → (∃ K, ∀ᵐ ω ∂μ, |Z ω| ≤ K) →
      (∀ ω, 0 ≤ Z ω) → ∫ ω, Z ω * recentred μ (ℱ j) t (ξ j) ω ^ 2 ∂μ ≤ V * ∫ ω, Z ω ∂μ :=
    fun j Z hZ hK hZ0 => integral_mul_recentred_sq_le (ℱ.le j) ht.le (hξm j) (hI j).2 (hvar j) hZ hK hZ0
  refine ⟨bm_partialSum ℱ hζm hζb n, integral_partialSum_eq_zero ℱ hζm hζb hmart n,
    integral_partialSum_sq_le ℱ hζm hζb hmart hvar' hV n, ?_, ?_, ?_, ?_⟩
  · exact integral_partialSum_pow4_le ℱ hζm hζb hmart hvar' hV n
  · -- second moment lower bound
    have hsq := integral_partialSum_sq_eq ℱ hζm hζb hmart n
    have : ∀ j ∈ Finset.range n, t ^ η * ∫ ω, ξ j ω ^ 2 ∂μ ≤
        2 * (t ^ η * ∫ ω, recentred μ (ℱ j) t (ξ j) ω ^ 2 ∂μ) + 8 * C := fun j _ =>
      step_sq_lower (ℱ.le j) ht hη (hint j) (hI j).1 (hI j).2 (hmom j) (hmean j)
    have := Finset.sum_le_sum this
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    unfold truncSum
    rw [hsq]
    linarith
  · have hN : Integrable (partialSum ξ n) μ :=
      integrable_finsetSum _ fun j _ => (hI j).1
    exact (hN.sub (bm_partialSum ℱ hζm hζb n).integrable).abs
  · have hN : Integrable (partialSum ξ n) μ :=
      integrable_finsetSum _ fun j _ => (hI j).1
    have hW : ∀ j, Integrable (fun ω => |ξ j ω - clampFn t (ξ j) ω|) μ := fun j =>
      (integrable_sub_clampFn ht.le (hI j).1).abs
    have hMj : ∀ j, Integrable (fun ω => |(μ[clampFn t (ξ j) | ℱ j]) ω|) μ := fun j =>
      (bm_condExp_clampFn (ℱ.le j) ht.le (hξm j)).integrable.abs
    have hG : Integrable (fun ω => ∑ j ∈ Finset.range n,
        (|ξ j ω - clampFn t (ξ j) ω| + |(μ[clampFn t (ξ j) | ℱ j]) ω|)) μ :=
      integrable_finsetSum _ fun j _ => (hW j).add (hMj j)
    have hpt : ∀ ω, |partialSum ξ n ω - truncSum μ ℱ ξ t n ω| ≤ ∑ j ∈ Finset.range n,
        (|ξ j ω - clampFn t (ξ j) ω| + |(μ[clampFn t (ξ j) | ℱ j]) ω|) := by
      intro ω
      have e : partialSum ξ n ω - truncSum μ ℱ ξ t n ω = ∑ j ∈ Finset.range n,
          ((ξ j ω - clampFn t (ξ j) ω) + (μ[clampFn t (ξ j) | ℱ j]) ω) := by
        unfold truncSum partialSum
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [recentred]; ring
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_add_le _ _)
    have hint1 : ∫ ω, |partialSum ξ n ω - truncSum μ ℱ ξ t n ω| ∂μ ≤ ∫ ω, ∑ j ∈ Finset.range n,
        (|ξ j ω - clampFn t (ξ j) ω| + |(μ[clampFn t (ξ j) | ℱ j]) ω|) ∂μ :=
      integral_mono ((hN.sub (bm_partialSum ℱ hζm hζb n).integrable).abs) hG hpt
    have hGj : ∀ j ∈ Finset.range n, Integrable (fun ω => |ξ j ω - clampFn t (ξ j) ω|
        + |(μ[clampFn t (ξ j) | ℱ j]) ω|) μ := fun j _ => (hW j).add (hMj j)
    rw [integral_finsetSum _ hGj] at hint1
    have hj : ∀ j ∈ Finset.range n, t ^ (1 + η) * ∫ ω, (|ξ j ω - clampFn t (ξ j) ω|
        + |(μ[clampFn t (ξ j) | ℱ j]) ω|) ∂μ ≤ 2 * C := by
      intro j _
      rw [integral_add (hW j) (hMj j), mul_add]
      have a1 := tail_abs ht hη (hint j) (hI j).1 (hmom j)
      have a2 := integral_abs_condExp_clampFn_le (m := ℱ j) ht.le (hI j).1 (hmean j)
      have a3 : 0 ≤ t ^ (1 + η) := by positivity
      have := mul_le_mul_of_nonneg_left a2 a3
      linarith
    have := Finset.sum_le_sum hj
    rw [← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have a3 : 0 ≤ t ^ (1 + η) := by positivity
    have := mul_le_mul_of_nonneg_left hint1 a3
    nlinarith

end Estimates

section Main


theorem anticoncentration_exists {α β D : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) :
    ∃ c > 0, ∃ p > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : Ω → ℝ), Measurable M → Integrable M μ → Integrable (fun ω => M ω ^ 2) μ →
      Integrable (fun ω => M ω ^ 4) μ → ∀ {s : ℝ}, 0 < s → ∫ ω, M ω ∂μ = 0 →
      α * s ^ 2 ≤ ∫ ω, M ω ^ 2 ∂μ → ∫ ω, M ω ^ 2 ∂μ ≤ β * s ^ 2 → ∫ ω, M ω ^ 4 ∂μ ≤ D * s ^ 4 →
      p ≤ μ.real {ω | M ω ≤ -c * s} := by
  have hδ1 : 1 ≤ 2 * D / α + 1 := by
    have : 0 ≤ 2 * D / α := by positivity
    linarith
  have hδpos : 0 < 2 * D / α + 1 := by linarith
  refine ⟨α / (8 * (2 * D / α + 1)), by positivity, α ^ 2 / (64 * (2 * D / α + 1) ^ 2 * β),
    by positivity, ?_⟩
  intro Ω _ μ _ M hM h1 h2 h4 s hs hmean hlow hup h4b
  refine anticoncentration μ M hM h1 h2 h4 hs hα hβ hδpos ?_ hmean hlow hup h4b
  set δ := 2 * D / α + 1 with hδ
  have h1 : 2 * D / α ≤ δ := by linarith
  have h2 : δ ≤ δ ^ 2 := by nlinarith
  have h3 : 2 * D ≤ α * δ := by
    have := (div_le_iff₀ hα).1 h1; linarith
  nlinarith

/-- Transfer of a lower deviation from `Ñ` to `N`. -/
theorem transfer_lower_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N M : Ω → ℝ) {c p t η C : ℝ} (hc : 0 < c) (hp : 0 < p) (ht : 0 < t)
    (hη : 0 < η) (hC : 0 ≤ C)
    (hM : p ≤ μ.real {ω | M ω ≤ -c * t}) (hint : Integrable (fun ω => |N ω - M ω|) μ)
    (hbound : t ^ (1 + η) * ∫ ω, |N ω - M ω| ∂μ ≤ 2 * C * t ^ 2)
    (hK : 8 * C ≤ c * p * t ^ η) :
    p / 2 ≤ μ.real {ω | N ω ≤ -(c / 2) * t} := by
  have hsub : {ω | M ω ≤ -c * t} ⊆
      {ω | N ω ≤ -(c / 2) * t} ∪ {ω | c * t / 2 ≤ |N ω - M ω|} := by
    intro ω hω
    by_cases h : N ω ≤ -(c / 2) * t
    · exact Or.inl h
    · right
      have hω' : M ω ≤ -c * t := hω
      have : c * t / 2 ≤ N ω - M ω := by push Not at h; linarith
      exact this.trans (le_abs_self _)
  have hAB := hM.trans (measureReal_mono hsub)
  have hunion := measureReal_union_le (μ := μ) {ω | N ω ≤ -(c / 2) * t}
    {ω | c * t / 2 ≤ |N ω - M ω|}
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => |N ω - M ω|)
    (ae_of_all _ fun ω => abs_nonneg _) hint (c * t / 2)
  have hCr : μ.real {ω | c * t / 2 ≤ |N ω - M ω|} ≤ p / 2 := by
    set r := μ.real {ω | c * t / 2 ≤ |N ω - M ω|} with hr
    have hp1 : t ^ (1 + η) = t * t ^ η := by rw [Real.rpow_add ht, Real.rpow_one]
    have htη : 0 < t ^ η := Real.rpow_pos_of_pos ht η
    have e2 := mul_le_mul_of_nonneg_left hmark (Real.rpow_nonneg ht.le (1 + η))
    have e3 : t * t ^ η * (c * t / 2 * r) ≤ 2 * C * t ^ 2 := by
      rw [← hp1]; exact e2.trans hbound
    have e5 : t ^ 2 * (t ^ η * c * r) ≤ t ^ 2 * (4 * C) := by nlinarith
    have e6 := le_of_mul_le_mul_left e5 (by positivity)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htη hc]
  linarith

/-- Second-moment lower bound from the quadratic variation hypothesis. -/
theorem second_moment_lower {v C S Q n tη : ℝ} (hv : 0 < v) (hn : 0 < n) (htη : 0 < tη)
    (hK : 16 * C / v ≤ tη) (hS : v * n ≤ S)
    (hQ : tη * S ≤ 2 * (tη * Q) + 8 * C * n) : v / 4 * n ≤ Q := by
  have h2 : 16 * C ≤ tη * v := by rw [div_le_iff₀ hv] at hK; exact hK
  have h1 : tη * (v * n) ≤ tη * S := mul_le_mul_of_nonneg_left hS htη.le
  have h3 : tη * (v * n / 4) ≤ tη * Q := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hn.le]
  have := le_of_mul_le_mul_left h3 htη
  linarith

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m0) {ξ : ℕ → Ω → ℝ} {V C η v : ℝ}

/-- **Lower deviation bound for martingales** (abstract core of Lemma 3.12), with the unconditional
`(2+η)`-moment bound. -/
theorem martingale_lower_deviation_of_integral_moment
    (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (hη : 0 < η)
    (hint : ∀ j, Integrable (fun ω => |ξ j ω| ^ (2 + η)) μ)
    (hmean : ∀ j, μ[ξ j | ℱ j] =ᵐ[μ] 0)
    (hvar : ∀ j, μ[fun ω => ξ j ω ^ 2 | ℱ j] ≤ᵐ[μ] fun _ => V)
    (hmom : ∀ j, ∫ ω, |ξ j ω| ^ (2 + η) ∂μ ≤ C)
    (hV : 0 < V) (hv : 0 < v)
    (hqv : ∃ n₀ : ℕ, ∀ n ≥ n₀, v * n ≤ ∑ j ∈ Finset.range n, ∫ ω, ξ j ω ^ 2 ∂μ) :
    ∃ c > 0, ∃ p > 0, ∃ n₁ : ℕ, ∀ n ≥ n₁,
      p ≤ μ.real {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ -c * Real.sqrt n} := by
  obtain ⟨n₀, hn₀⟩ := hqv
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => by positivity).trans (hmom 0)
  obtain ⟨c0, hc0, p0, hp0, hanti⟩ := anticoncentration_exists.{u}
    (α := v / 4) (β := V) (D := 4 * V ^ 2 + 12 * V) (by positivity) hV (by positivity)
  refine ⟨c0 / 2, by positivity, p0 / 2, by positivity, ?_⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      16 * C / v + 8 * C / (c0 * p0) + 1 ≤ (Real.sqrt n) ^ η := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ η) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hη
    have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (h1.comp h2).eventually_ge_atTop _
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max n₀ n₂) 1, fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have ht2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
  have hKt := hn₂ n hn2
  have htη : 0 < Real.sqrt n ^ η := Real.rpow_pos_of_pos ht η
  have hK1 : 16 * C / v ≤ Real.sqrt n ^ η := by
    have : 0 ≤ 8 * C / (c0 * p0) := by positivity
    linarith
  have hK2 : 8 * C / (c0 * p0) ≤ Real.sqrt n ^ η := by
    have : 0 ≤ 16 * C / v := by positivity
    linarith
  obtain ⟨hBm, hmean0, hsq, hfour, hlow, hNint, hNbound⟩ :=
    truncation_estimates ℱ hξ hη hint hmean hvar hmom hV.le ht n
  have hζm := recentred_stronglyMeasurable (μ := μ) ℱ hξ ht.le
  have hMmeas : Measurable (truncSum μ ℱ ξ (Real.sqrt n) n) :=
    ((stronglyMeasurable_partialSum ℱ hζm n).mono (ℱ.le n)).measurable
  have hlowM := second_moment_lower hv hnpos htη hK1 (hn₀ n hn0) hlow
  have hupM : ∫ ω, truncSum μ ℱ ξ (Real.sqrt n) n ω ^ 2 ∂μ ≤ V * Real.sqrt n ^ 2 := by
    rw [ht2]; exact hsq
  have h4M : ∫ ω, truncSum μ ℱ ξ (Real.sqrt n) n ω ^ 4 ∂μ
      ≤ (4 * V ^ 2 + 12 * V) * Real.sqrt n ^ 4 := by
    have e : (4 * V ^ 2 + 12 * V) * Real.sqrt n ^ 4
        = 4 * V ^ 2 * n ^ 2 + 3 * (2 * Real.sqrt n) ^ 2 * V * n := by
      have : Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
      rw [this, ht2]
      have : (2 * Real.sqrt n) ^ 2 = 4 * Real.sqrt n ^ 2 := by ring
      rw [this, ht2]; ring
    rw [e]; exact hfour
  have hM := hanti μ (truncSum μ ℱ ξ (Real.sqrt n) n) hMmeas hBm.integrable (hBm.pow 2).integrable
    (hBm.pow 4).integrable ht hmean0 (by rw [ht2]; exact hlowM) hupM h4M
  have hN := transfer_lower_deviation μ (fun ω => ∑ j ∈ Finset.range n, ξ j ω)
    (truncSum μ ℱ ξ (Real.sqrt n) n) hc0 hp0 ht hη hC0 hM hNint
    (by rw [ht2]; exact hNbound)
    (by
      have e4 : 8 * C ≤ c0 * p0 * Real.sqrt n ^ η := by
        rw [div_le_iff₀ (by positivity)] at hK2; linarith
      exact e4)
  exact hN

end Main

section Conditional

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m0) {ξ : ℕ → Ω → ℝ} {V C η v : ℝ}

/-- **Lower deviation bound for martingales** (abstract core of Lemma 3.12).

`ξ j` is `ℱ (j+1)`-measurable with `E[ξ j | ℱ j] = 0`, conditional variance `≤ V`, conditional
`(2+η)`-moment `≤ C` (with the integrability of `|ξ j|^(2+η)`), and quadratic variation
`∑_{j<n} E ξ_j² ≥ v n` for large `n`. Then `P(∑_{j<n} ξ_j ≤ -c √n) ≥ p` for large `n`. -/
theorem martingale_lower_deviation
    (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (hη : 0 < η)
    (hint : ∀ j, Integrable (fun ω => |ξ j ω| ^ (2 + η)) μ)
    (hmean : ∀ j, μ[ξ j | ℱ j] =ᵐ[μ] 0)
    (hvar : ∀ j, μ[fun ω => ξ j ω ^ 2 | ℱ j] ≤ᵐ[μ] fun _ => V)
    (hmom : ∀ j, μ[fun ω => |ξ j ω| ^ (2 + η) | ℱ j] ≤ᵐ[μ] fun _ => C)
    (hV : 0 < V) (hv : 0 < v)
    (hqv : ∃ n₀ : ℕ, ∀ n ≥ n₀, v * n ≤ ∑ j ∈ Finset.range n, ∫ ω, ξ j ω ^ 2 ∂μ) :
    ∃ c > 0, ∃ p > 0, ∃ n₁ : ℕ, ∀ n ≥ n₁,
      p ≤ μ.real {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ -c * Real.sqrt n} := by
  refine martingale_lower_deviation_of_integral_moment (C := C) ℱ hξ hη hint hmean hvar (fun j => ?_) hV hv hqv
  calc ∫ ω, |ξ j ω| ^ (2 + η) ∂μ = ∫ ω, (μ[fun ω => |ξ j ω| ^ (2 + η) | ℱ j]) ω ∂μ :=
        (integral_condExp (ℱ.le j)).symm
    _ ≤ ∫ _ω, C ∂μ := integral_mono_ae integrable_condExp (integrable_const _) (hmom j)
    _ = C := by simp

end Conditional

end BipolarBusemann.Infrastructure.Probability
