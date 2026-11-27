/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Divergence
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Deviation

/-!
# Lemma 3.12 (generic form): `∑ₙ P̂₀(Aₙ ∩ Bₙ) = ∞`

Assembly of the direct route (design `fluctuation-design.md` §4, Steps 1–4): the lower deviation
`P̂₀[R_n ≤ -c √n] ≥ p` (`Phat_zero_Rsum_lower`) and Doob's bound
`P̂₀[max_{j ≤ n} L_j ≥ K √n] ≤ p/2` (`Phat_zero_max_le`) give, for `n = n_k ≍ k²`, an event of
probability `≥ p/2` on which `R` first hits `-k` before time `n_k` at a point where `L ≤ K' k`.
That is condition (G) of `tsum_Phat_zero_A_inter_B_eq_top`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

/-- Choice of the time scale `n_k ≍ k²` with `k ≤ c √n_k` and `√n_k ≤ B k`. -/
theorem exists_timeScale {c : ℝ} (hc : 0 < c) (n1 : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k → ∃ nk : ℕ, n1 ≤ nk ∧ 1 ≤ nk ∧ (k : ℝ) ≤ c * √(nk : ℝ) ∧
      √(nk : ℝ) ≤ B * k := by
  set s := √((n1 : ℝ) + 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨1 / c + s, by positivity, fun k hk => ⟨⌈((k : ℝ) / c) ^ 2⌉₊ + n1 + 1, by omega, by omega,
    ?_, ?_⟩⟩
  · have h1 : ((k : ℝ) / c) ^ 2 ≤ ((⌈((k : ℝ) / c) ^ 2⌉₊ + n1 + 1 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (((k : ℝ) / c) ^ 2)
      have : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
      linarith
    have h2 : (k : ℝ) / c ≤ √(((⌈((k : ℝ) / c) ^ 2⌉₊ + n1 + 1 : ℕ) : ℝ)) := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) / c)] at this
    rw [div_le_iff₀ hc] at h2
    linarith
  · have h1 : ((⌈((k : ℝ) / c) ^ 2⌉₊ + n1 + 1 : ℕ) : ℝ) ≤ ((k : ℝ) / c + s) ^ 2 := by
      push_cast
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((k : ℝ) / c) ^ 2)
      have hs2 : s ^ 2 = (n1 : ℝ) + 2 := Real.sq_sqrt (by positivity)
      have : 0 ≤ (k : ℝ) / c * s := by positivity
      nlinarith
    have h2 : √(((⌈((k : ℝ) / c) ^ 2⌉₊ + n1 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / c + s := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) / c + s)] at this
    refine h2.trans ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (k : ℝ) / c = 1 / c * k := by ring
    rw [this]
    nlinarith

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep rstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- Under `P̂₀` the second coordinate is downward skip-free: `rstep (ω j) ≥ -1` for all `j`. -/
theorem ae_rstep_ge_neg_one (hR : RStepData q lstep rstep) :
    ∀ᵐ ω ∂(Phat q lstep 0), ∀ j, -1 ≤ rstep (ω j) := by
  rw [ae_all_iff]
  intro j
  have hq : q {s | ¬ (-1 ≤ rstep s)} = 0 := by
    refine measure_mono_null (fun s hs => ?_) (ae_iff.1 (ae_lstep_le_one (q := q) (lstep := lstep)))
    simp only [Set.mem_ofPred_eq] at hs ⊢
    intro hle
    apply hs
    rcases lt_or_ge (lstep s) 1 with h | h
    · have := hR.nonneg s (by omega); omega
    · have := (hR.eq_one_iff s).1 (by omega); omega
  rw [ae_iff]
  have h3 := map_eval_le (q := q) (lstep := lstep) 0 j {s | ¬ (-1 ≤ rstep s)}
  rw [Measure.map_apply (measurable_pi_apply j) (Set.to_countable _).measurableSet] at h3
  simp only [Measure.smul_apply, hq, smul_zero, nonpos_iff_eq_zero] at h3
  exact h3

variable (hR : RStepData q lstep rstep)
include hR

/-- **Lemma 3.12 (generic).** Under the hypotheses `RStepData` and a finite `(2+η)`-moment of
`rstep`, `∑ₙ P̂₀(Aₙ ∩ Bₙ) = ∞`. -/
theorem tsum_Phat_zero_A_inter_B {η : ℝ} (hη : 0 < η)
    (hmom : Integrable (fun s => |(rstep s : ℝ)| ^ (2 + η)) q) :
    ∑' n : ℕ, Phat q lstep 0 (Aset rstep n ∩ Bset lstep n) = ⊤ := by
  obtain ⟨c, hc, p, hp, n1, hdev⟩ := Phat_zero_Rsum_lower hR hη hmom
  obtain ⟨B, hB, hscale⟩ := exists_timeScale hc n1
  set M := 2 * driftConst q lstep * persistConst (q.map lstep) with hM
  have hM0 : 0 ≤ M := by
    have := driftConst_nonneg (q := q) (lstep := lstep)
    have := persistConst_pos (p := q.map lstep)
    positivity
  set K := 2 * M / p + 1 with hK
  have hK0 : 0 < K := by positivity
  have hMK : M / K ≤ p / 2 := by
    rw [div_le_iff₀ hK0, hK]
    have : 2 * M / p * p = 2 * M := by field_simp
    nlinarith
  refine tsum_Phat_zero_A_inter_B_eq_top (K := K * B) (p := p / 2) (k0 := 1)
    (mul_nonneg hK0.le hB.le) (by positivity) fun k hk => ?_
  obtain ⟨nk, hn1, hn0, hck, hBk⟩ := hscale k hk
  set P := Phat q lstep 0
  set E1 : Set (ℕ → α) := {ω | (Lsum rstep nk ω : ℝ) ≤ -c * √(nk : ℝ)} with hE1
  set E2 : Set (ℕ → α) := {ω | ∃ j ≤ nk, K * √(nk : ℝ) ≤ (Lsum lstep j ω : ℝ)} with hE2
  have hP1 : p ≤ (P E1).toReal := hdev nk hn1
  have hP2 : (P E2).toReal ≤ p / 2 :=
    (Phat_zero_max_le (q := q) (lstep := lstep) hn0 hK0).trans hMK
  have hE2m : MeasurableSet E2 := by
    have : E2 = ⋃ j ∈ Finset.range (nk + 1), {ω | K * √(nk : ℝ) ≤ (Lsum lstep j ω : ℝ)} := by
      ext ω; simp [hE2, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_le measurable_const (measurable_from_top.comp (measurable_Lsum lstep j))
  -- the good event
  have hsub : E1 \ E2 ∩ {ω | ∀ j, -1 ≤ rstep (ω j)} ⊆ Gset lstep rstep (K * B) k := by
    rintro ω ⟨⟨hω1, hω2⟩, hsf⟩
    simp only [hE1, hE2, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω1 hω2
    have hRn : Lsum rstep nk ω ≤ -(k : ℤ) := by
      have : (Lsum rstep nk ω : ℝ) ≤ -(k : ℝ) := by nlinarith [hω1]
      exact_mod_cast this
    obtain ⟨m, hm, hmR, hmlt⟩ := exists_first_hit (fun j => Lsum rstep j ω) (by simp [Lsum])
      (fun j => by
        have := hsf j
        simp only [Lsum_succ]; omega) k nk hRn
    refine ⟨m, fun j hj => ?_, hmR, ?_⟩
    · have := hmlt j hj; omega
    · have := hω2 m hm
      have h3 : K * √(nk : ℝ) ≤ K * B * k := by
        have := mul_le_mul_of_nonneg_left hBk hK0.le; linarith
      linarith
  have hsfm : P {ω | ∀ j, -1 ≤ rstep (ω j)}ᶜ = 0 := by
    have := ae_rstep_ge_neg_one hR; rw [ae_iff] at this; exact this
  have hmeasSF : MeasurableSet {ω : ℕ → α | ∀ j, -1 ≤ rstep (ω j)} := by
    have : {ω : ℕ → α | ∀ j, -1 ≤ rstep (ω j)} = ⋂ j, {ω | -1 ≤ rstep (ω j)} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      show MeasurableSet ((fun ω : ℕ → α => ω j) ⁻¹' {s : α | -1 ≤ rstep s}) from
        (measurable_pi_apply j) (Set.to_countable {s : α | -1 ≤ rstep s}).measurableSet
  have hG : P (E1 \ E2) ≤ P (Gset lstep rstep (K * B) k) := by
    calc P (E1 \ E2) ≤ P (E1 \ E2 ∩ {ω | ∀ j, -1 ≤ rstep (ω j)}) +
          P {ω | ∀ j, -1 ≤ rstep (ω j)}ᶜ := by
          refine le_trans (measure_mono (fun ω hω => ?_)) (measure_union_le _ _)
          by_cases h : ω ∈ {ω : ℕ → α | ∀ j, -1 ≤ rstep (ω j)}
          · exact Or.inl ⟨hω, h⟩
          · exact Or.inr h
      _ ≤ P (Gset lstep rstep (K * B) k) := by rw [hsfm, add_zero]; exact measure_mono hsub
  have hkey : P E1 ≤ P (Gset lstep rstep (K * B) k) + P E2 := by
    calc P E1 ≤ P ((E1 \ E2) ∪ E2) := measure_mono (fun ω hω => by
          by_cases h : ω ∈ E2
          · exact Or.inr h
          · exact Or.inl ⟨hω, h⟩)
      _ ≤ P (E1 \ E2) + P E2 := measure_union_le _ _
      _ ≤ _ := add_le_add_left hG _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hkey
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  linarith

end BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312
