/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Probability.ReverseMartCor

/-!
# Non-vacuity of the reverse-martingale corollaries

The tail σ-algebras `F k = ⨆ i ≥ k, s i` of an independent sequence of σ-algebras `s` form an
antitone family with `⨅ k, F k = limsup s atTop`, which is `P`-trivial by Kolmogorov's 0-1 law
(`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`).  So the hypotheses of
`tendsto_eLpNorm_condExp_sub_integral` are satisfiable.  We instantiate this with the coordinate
σ-algebras of an i.i.d. fair coin sequence on `ℕ → Bool`
(`coin_tendsto_eLpNorm_condExp_sub_integral`).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.ReverseMart

/-- Coordinate projections are independent under an infinite product measure. -/
theorem eval_iIndepFun_infinitePi {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : ι) (ω : ι → α) => ω i) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  simp [Measure.infinitePi_map_eval]

/-- The tail σ-algebras `F k = ⨆ i ≥ k, s i` of a sequence of σ-algebras. -/
abbrev tailFamily {Ω : Type*} (s : ℕ → MeasurableSpace Ω) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ≥ k, s i

/-- The tail family is antitone. -/
theorem tailFamily_antitone {Ω : Type*} (s : ℕ → MeasurableSpace Ω) : Antitone (tailFamily s) :=
  fun _ _ hkl => iSup₂_mono' fun i hi => ⟨i, hkl.trans hi, le_rfl⟩

/-- The intersection of the tails is `limsup s atTop`. -/
theorem iInf_tailFamily {Ω : Type*} (s : ℕ → MeasurableSpace Ω) :
    (⨅ k, tailFamily s k) = limsup s atTop := by
  rw [limsup_eq_iInf_iSup_of_nat]

/-- Each tail σ-algebra lies below the ambient one. -/
theorem tailFamily_le {Ω : Type*} {m0 : MeasurableSpace Ω} {s : ℕ → MeasurableSpace Ω}
    (hle : ∀ n, s n ≤ m0) (k : ℕ) : tailFamily s k ≤ m0 :=
  iSup₂_le fun i _ => hle i

/-- Kolmogorov's 0-1 law for `⨅ k, tailFamily s k`. -/
theorem tail_trivial_of_iIndep {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ → MeasurableSpace Ω} (hle : ∀ n, s n ≤ m0)
    (hind : iIndep s P) (t : Set Ω) (ht : MeasurableSet[⨅ k, tailFamily s k] t) :
    P t = 0 ∨ P t = 1 := by
  rw [iInf_tailFamily] at ht
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hle hind ht

/-- Downward `L²` convergence to the mean for the tail σ-algebras of an independent sequence. -/
theorem tendsto_eLpNorm_condExp_tailFamily_sub_integral {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → MeasurableSpace Ω}
    (hle : ∀ n, s n ≤ m0) (hind : iIndep s P) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Tendsto (fun k => eLpNorm (condExp (tailFamily s k) P f - fun _ => ∫ x, f x ∂P) 2 P)
      atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp_sub_integral (tailFamily_le hle) (tailFamily_antitone s)
    (tail_trivial_of_iIndep hle hind) hf

/-- Non-vacuity: fair coin flips `ω : ℕ → Bool`; the coordinate σ-algebras. -/
abbrev coinSigma (i : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance

/-- Bias `1/2`. -/
def coinBias : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The law of an i.i.d. fair coin sequence. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false coinBias

instance : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance

/-- Coordinate σ-algebras lie below the product one. -/
theorem coinSigma_le (i : ℕ) : coinSigma i ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  (measurable_pi_apply i).comap_le

/-- The coordinate σ-algebras of the coin sequence are independent. -/
theorem iIndep_coinSigma : iIndep coinSigma coinMeasure :=
  eval_iIndepFun_infinitePi (fun _ : ℕ => bernoulliMeasure true false coinBias)

/-- For i.i.d. fair coins and any `f ∈ L²`, `E[f | σ(ω_i, i ≥ k)] → E[f]` in `L²`. -/
theorem coin_tendsto_eLpNorm_condExp_sub_integral {f : (ℕ → Bool) → ℝ}
    (hf : MemLp f 2 coinMeasure) :
    Tendsto (fun k => eLpNorm (condExp (tailFamily coinSigma k) coinMeasure f -
      fun _ => ∫ x, f x ∂coinMeasure) 2 coinMeasure) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp_tailFamily_sub_integral coinSigma_le iIndep_coinSigma hf

/-- The product corollary is satisfiable: bounded `f, g` on the coin space with `E k = univ`. -/
theorem coin_tendsto_integral_condExp_mul_condExp {f g : (ℕ → Bool) → ℝ} {C : NNReal}
    (hf : AEStronglyMeasurable f coinMeasure) (hg : AEStronglyMeasurable g coinMeasure)
    (hfC : ∀ᵐ x ∂coinMeasure, |f x| ≤ C) (hgC : ∀ᵐ x ∂coinMeasure, |g x| ≤ C) :
    Tendsto (fun k => ∫ x, condExp (tailFamily coinSigma k) coinMeasure f x *
        condExp (tailFamily coinSigma k) coinMeasure g x *
        (Set.univ : Set (ℕ → Bool)).indicator (fun _ => (1 : ℝ)) x ∂coinMeasure) atTop
      (𝓝 ((∫ x, f x ∂coinMeasure) * ∫ x, g x ∂coinMeasure)) :=
  tendsto_integral_condExp_mul_condExp_mul_indicator (tailFamily_le coinSigma_le)
    (tailFamily_antitone coinSigma) (tail_trivial_of_iIndep coinSigma_le iIndep_coinSigma)
    hf hg hfC hgC (fun _ => MeasurableSet.univ) (by simp)

end BipolarBusemann.Infrastructure.ReverseMart
