/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Walk.incr
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Internal.LocalLimit.WindowConcentration
public import BipolarBusemann.Frozen.Anchors.prop_2_11_exists

/-!
# LOC-2 for the frozen walk law `W.lawZ` and the cone events

`Window` statements of `WindowConcentration` specialised to `S = Step`, `ν = W.nu`,
`μ = W.lawZ`, with the conditioning events `coneEvent (n k) ℓ r` (measurable, as `Zwalk` depends on
finitely many increments).  The hypotheses are exactly the conclusion of the sealed anchor
`prop_2_11_exists` (`StrictMono n`, `c₁, c₂ > 0`, `α ∈ (0, 1)`, and the lower bound on the cone
probability), so the assembly instantiates them with that anchor.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open BipolarBusemann.Infrastructure.BlockHoeffding
open BipolarBusemann.Internal.LocalLimit.Window

namespace BipolarBusemann.Internal.LocalLimit.WindowStep

open BipolarBusemann

theorem measurable_Zwalk (j : ℤ) : Measurable fun ξ : ℤ → Step => Zwalk ξ j := by
  have hvec : ∀ k : ℤ, Measurable fun ξ : ℤ → Step => (ξ k).vec := fun k =>
    (measurable_from_top (f := fun s : Step => s.vec)).comp (measurable_pi_apply k)
  have hincr : ∀ m n : ℤ, Measurable fun ξ : ℤ → Step => incr ξ m n := fun m n => by
    unfold incr
    exact Finset.measurable_sum _ fun k _ => hvec k
  unfold Zwalk
  split_ifs
  · exact hincr 0 j
  · exact (hincr j 0).neg

/-- The cone event `E(n, ℓ, r)` is a measurable subset of the path space. -/
theorem measurableSet_coneEvent' (n ℓ r : ℕ) : MeasurableSet (coneEvent n ℓ r) := by
  unfold coneEvent
  by_cases hn : 1 ≤ n
  · have h1 : MeasurableSet {ξ : ℤ → Step |
        Zwalk ξ ((n : ℤ) - 1) = ((ℓ : ℤ) - 1, 1 - (r : ℤ))} :=
      measurable_Zwalk _ (measurableSet_singleton _)
    have h2 : MeasurableSet {ξ : ℤ → Step | ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) - 1 →
        0 ≤ (Zwalk ξ j).1 ∧ 1 - (r : ℤ) ≤ (Zwalk ξ j).2} := by
      simp only [Set.setOf_forall]
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter
        fun _ => ?_
      exact measurable_Zwalk j (MeasurableSet.of_discrete (s := {z : ℤ × ℤ |
        0 ≤ z.1 ∧ 1 - (r : ℤ) ≤ z.2}))
    have := h1.inter h2
    convert this using 1
    ext ξ
    simp [hn]
  · have : {ξ : ℤ → Step | 1 ≤ n ∧ Zwalk ξ ((n : ℤ) - 1) = ((ℓ : ℤ) - 1, 1 - (r : ℤ)) ∧
        ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) - 1 → 0 ≤ (Zwalk ξ j).1 ∧ 1 - (r : ℤ) ≤ (Zwalk ξ j).2} = ∅ := by
      ext ξ; simp [hn]
    rw [this]; exact MeasurableSet.empty

/-- **LOC-2, tail form, for the cone conditioning.**  With `F` the empirical frequency of the
pattern `a` among the `n k - w` windows inside `[1, n k - 1]`, the conditional probability (given
the cone event `E(n k, ℓ, r)`) that `F` deviates from `∏ ν {a i}` by more than `δ + w/(n k - w)`
tends to `0`. -/
theorem loc2_cone_tail (w : ℕ) (hw : 0 < w) (a : Fin w → Step)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => ((W.lawZ[|coneEvent (n k) ℓ r]).real
      {ω | δ + (w : ℝ) / ((n k - w : ℕ) : ℝ) <
        |empFreq (n k - w) w a ω - ∏ i, W.nu.real {a i}|})) atTop (𝓝 0) :=
  loc2_tail (ν := W.nu) w hw a (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow δ hδ

/-- **LOC-2 for the cone conditioning:** the probability, under `W.lawZ` conditioned on
`E(n k, ℓ, r)`, that the window at a uniform inside position equals `a` converges to
`∏ ν {a i}`. -/
theorem loc2_cone_avg (w : ℕ) (hw : 0 < w) (a : Fin w → Step)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) :
    Tendsto (fun k => windowAvg (W.lawZ[|coneEvent (n k) ℓ r]) (n k - w) w a) atTop
      (𝓝 (∏ i, W.nu.real {a i})) :=
  loc2_avg (ν := W.nu) w hw a (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow

/-- The same for a uniform start in `{0, …, n k - 1}`. -/
theorem loc2_cone_uniform (w : ℕ) (hw : 0 < w) (a : Fin w → Step)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) :
    Tendsto (fun k => uniformWindowProb (W.lawZ[|coneEvent (n k) ℓ r]) (n k) w a) atTop
      (𝓝 (∏ i, W.nu.real {a i})) :=
  loc2_uniform (ν := W.nu) w hw a (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow

/-- The centered form: `P[ξ|[U-K+1, U+K] = a | E(n k, ℓ, r)] → ν^{⊗2K}(a)` for `U` uniform on
`{0, …, n k - 1}` independent of `ξ` (windows not inside `[1, n k - 1]` counting as failures). -/
theorem loc2_cone_centered (K : ℕ) (hK : 0 < K) (a : Fin (2 * K) → Step)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) :
    Tendsto (fun k => centeredWindowProb (W.lawZ[|coneEvent (n k) ℓ r]) (n k) K a) atTop
      (𝓝 (∏ i, W.nu.real {a i})) :=
  loc2_centered (ν := W.nu) K hK a (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow

/-- **Total-variation corollary** for the cone conditioning: the law of the window at a uniform
inside position converges to `ν^{⊗w}` in `ℓ¹` on `Step^w`. -/
theorem loc2_cone_tv (w : ℕ) (hw : 0 < w)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) :
    Tendsto (fun k => ∑' a : Fin w → Step,
      |windowAvg (W.lawZ[|coneEvent (n k) ℓ r]) (n k - w) w a - ∏ i, W.nu.real {a i}|)
      atTop (𝓝 0) :=
  loc2_tv (ν := W.nu) w hw (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow

/-- Total-variation corollary with the start uniform over all of `{0, …, n k - 1}`. -/
theorem loc2_cone_tv_uniform (w : ℕ) (hw : 0 < w)
    (W : Weights) (ℓ r : ℕ) (n : ℕ → ℕ) (hn : StrictMono n) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤
      W.lawZ (coneEvent (n k) ℓ r)) :
    Tendsto (fun k => ∑' a : Fin w → Step,
      |uniformWindowProb (W.lawZ[|coneEvent (n k) ℓ r]) (n k) w a - ∏ i, W.nu.real {a i}|)
      atTop (𝓝 0) :=
  loc2_tv_uniform (ν := W.nu) w hw (fun k => coneEvent (n k) ℓ r)
    (fun k => measurableSet_coneEvent' _ _ _) n hn.tendsto_atTop hc₁ hc₂.le hα.2 hlow

/-- Non-vacuity: the sealed anchor `prop_2_11_exists` supplies the hypotheses, so for every
weight set and window pattern the window average and the total-variation distance converge along
an admissible cone sequence. -/
theorem loc2_cone_of_anchor (W : Weights) (w : ℕ) (hw : 0 < w) (a : Fin w → Step) :
    ∃ ℓ r : ℕ, ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => windowAvg (W.lawZ[|coneEvent (n k) ℓ r]) (n k - w) w a) atTop
        (𝓝 (∏ i, W.nu.real {a i})) ∧
      Tendsto (fun k => ∑' b : Fin w → Step,
        |windowAvg (W.lawZ[|coneEvent (n k) ℓ r]) (n k - w) w b - ∏ i, W.nu.real {b i}|)
        atTop (𝓝 0) := by
  obtain ⟨ℓ, r, -, -, n, hn, -, c₁, c₂, α, hc₁, hc₂, hα, hlow⟩ := prop_2_11_exists W
  exact ⟨ℓ, r, n, hn, loc2_cone_avg w hw a W ℓ r n hn hc₁ hc₂ hα hlow,
    loc2_cone_tv w hw W ℓ r n hn hc₁ hc₂ hα hlow⟩

end BipolarBusemann.Internal.LocalLimit.WindowStep
