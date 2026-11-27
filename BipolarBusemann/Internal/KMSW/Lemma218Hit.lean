module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Cyl
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Infrastructure.Walk.Fluct.Recurrence
public import BipolarBusemann.Frozen.KMSW.tauR

/-!
# The hitting time `τ_r` is almost surely finite (packet K8, Lemma 2.18)

The walk `-R` has the step law `W.nu.map negR`, which is an upward skip-free, centred, square-integrable law
(`instSkipFreeStepLawNegR`); by Hewitt-Savage and the CLT recurrence of `Fluct.Recurrence`, `-R` is unbounded
above almost surely, hence (skip-free) it hits every level `r ≥ 1` (`lawN_not_hit`).  Consequently
`lawZ {τ_r = ⊤} = 0` (`lawZ_tauR_top`).
-/

open scoped ENNReal NNReal
open MeasureTheory

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Lemma218

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Walk

/-- The negated second coordinate of a step. -/
def negR (s : Step) : ℤ := -(Rstep s)

theorem measurable_negR : Measurable negR := measurable_of_countable _

theorem integrable_Rstep_sq (W : Weights) : Integrable (fun s => ((Rstep s : ℤ) : ℝ) ^ 2) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Rstep_face, mom, enorm_pow, Int.cast_natCast, Real.enorm_natCast, one_mul]
    exact (sq_le_succ_rpow' W.η_pos.le y).trans le_add_self

instance instSkipFreeStepLawNegR (W : Weights) : SkipFreeStepLaw (W.nu.map negR) where
  measure_univ := by
    rw [Measure.map_apply measurable_negR MeasurableSet.univ]
    simp
  ae_le_one := by
    rw [ae_map_iff measurable_negR.aemeasurable (.of_discrete)]
    refine Filter.Eventually.of_forall fun s => ?_
    cases s <;> simp [negR]
  pos_one := by
    rw [Measure.map_apply measurable_negR (measurableSet_singleton _)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) (fun s hs => ?_))
    · rw [nu_singleton]; exact c_pos W
    · simp only [Set.mem_singleton_iff] at hs
      subst hs; simp [negR]
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_negR.aemeasurable]
    simpa [negR, Function.comp_def] using integrable_Rstep_sq W
  integral_id := by
    rw [integral_map measurable_negR.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp only [negR, Int.cast_neg, integral_neg, integral_Rstep W, neg_zero]

/-- The coordinatewise map `ζ ↦ (negR (ζ i))_i`. -/
def phiR (ζ : ℕ → Step) : ℕ → ℤ := fun i => negR (ζ i)

theorem measurable_phiR : Measurable phiR :=
  measurable_pi_iff.2 fun i => measurable_negR.comp (measurable_pi_apply i)

theorem map_lawN_phiR (W : Weights) : W.lawN.map phiR = iidLaw (W.nu.map negR) := by
  unfold Weights.lawN
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => negR)
    (fun _ => measurable_negR)

theorem walkSum_phiR (ζ : ℕ → Step) (j : ℕ) : walkSum j (phiR ζ) = -(ZwalkN ζ j).2 := by
  simp [walkSum, phiR, ZwalkN, negR, Rstep, Prod.snd_sum, Finset.sum_neg_distrib]

/-- The deterministic part: a skip-free upward unbounded walk hits every level. -/
theorem exists_hit (ω : ℕ → ℤ) (hω : ∀ i, ω i ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    (hu : ω ∈ unboundedEvent) : ∃ n, 1 ≤ n ∧ walkSum n ω = r := by
  obtain ⟨m, -, hm⟩ := hu r 0
  classical
  have hex : ∃ n, (r : ℤ) ≤ walkSum n ω := ⟨m, hm⟩
  let n0 := Nat.find hex
  have h0 : (r : ℤ) ≤ walkSum n0 ω := Nat.find_spec hex
  have hn0 : n0 ≠ 0 := by
    intro h; rw [h] at h0; simp at h0; omega
  obtain ⟨k, hk⟩ : ∃ k, n0 = k + 1 := ⟨n0 - 1, by omega⟩
  have h1 : ¬ (r : ℤ) ≤ walkSum k ω := Nat.find_min hex (by omega)
  refine ⟨n0, by omega, ?_⟩
  rw [hk, walkSum_succ] at h0 ⊢
  have := hω k
  omega

theorem lawN_not_hit (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    W.lawN {ζ : ℕ → Step | ¬ ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(r : ℤ)} = 0 := by
  have hP : IsProbabilityMeasure W.lawN := by unfold Weights.lawN; infer_instance
  have hU : iidLaw (W.nu.map negR) unboundedEvent = 1 := by
    have hHS := DirectedDistances.Probability.infinitePi_hs_zero_one (W.nu.map negR) unboundedEvent
      measurableSet_unboundedEvent fun σ hσ => unboundedEvent_perm σ hσ
    rcases hHS with h0 | h1
    · exact absurd h0 (measure_unboundedEvent_pos (p := W.nu.map negR)).ne'
    · exact h1
  have hm : MeasurableSet (phiR ⁻¹' unboundedEvent) := measurable_phiR measurableSet_unboundedEvent
  have h1 : W.lawN (phiR ⁻¹' unboundedEvent) = 1 := by
    rw [← Measure.map_apply measurable_phiR measurableSet_unboundedEvent, map_lawN_phiR, hU]
  have h2 : W.lawN (phiR ⁻¹' unboundedEvent)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hm]; exact h1
  have hsub : {ζ : ℕ → Step | ¬ ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(r : ℤ)} ⊆
      (phiR ⁻¹' unboundedEvent)ᶜ := by
    intro ζ hζ hU'
    apply hζ
    have hu : phiR ζ ∈ unboundedEvent := hU'
    obtain ⟨n, hn, hs⟩ := exists_hit (phiR ζ)
      (fun i => by cases hz : ζ i <;> simp [phiR, negR, hz]) r hr hu
    refine ⟨n, hn, ?_⟩
    rw [walkSum_phiR] at hs
    omega
  exact measure_mono_null hsub h2

theorem measurable_ZwalkN (n : ℕ) : Measurable (fun ζ : ℕ → Step => ZwalkN ζ n) := by
  unfold ZwalkN
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun s : Step => s.vec)).comp (measurable_pi_apply i)

theorem lawZ_tauR_top (W : Weights) (r : ℕ) (hr : 1 ≤ r) : W.lawZ {ξ | tauR r ξ = ⊤} = 0 := by
  have hm : MeasurableSet {ζ : ℕ → Step | ¬ ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(r : ℤ)} := by
    have : {ζ : ℕ → Step | ¬ ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(r : ℤ)} =
        ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), {ζ : ℕ → Step | (ZwalkN ζ n).2 = -(r : ℤ)}ᶜ := by
      ext ζ; simp
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_
    exact (measurable_ZwalkN n).snd (measurableSet_singleton (-(r : ℤ)))
  have hsub : {ξ | tauR r ξ = ⊤} ⊆
      BipolarBusemann.Internal.LocalLimit.twoToOne ⁻¹'
        {ζ : ℕ → Step | ¬ ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(r : ℤ)} := by
    intro ξ hξ ⟨n, hn, hR⟩
    have hξ' : tauR r ξ = ⊤ := hξ
    have hle : tauR r ξ ≤ (n : ℕ∞) := by
      refine iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ n).2 = -(r : ℤ)}) => (n : ℕ∞))
        n ⟨hn, ?_⟩
      rw [BipolarBusemann.Internal.LocalLimit.Zwalk_twoToOne]; exact hR
    rw [hξ'] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top n)
  refine measure_mono_null hsub ?_
  rw [(BipolarBusemann.Internal.LocalLimit.measurePreserving_twoToOne W).measure_preimage
    hm.nullMeasurableSet]
  exact lawN_not_hit W r hr

end Lemma218

end BipolarBusemann

end

end
