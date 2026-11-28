module

public import Mathlib

/-!
# A measurable continuous modification of a process with continuous paths (packet IP6)

Given processes `B i : ℝ≥0 → Ω → ℝ` (`i` in an arbitrary type) with continuous paths and each
`B i t` almost-everywhere measurable, `exists_measurable_modification` produces a measurable
co-null set `G` and processes `B'' i` with continuous paths, each `B'' i t` measurable, and
`B'' i t ω = B i t ω` for all `i`, `t` and all `ω ∈ G`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter

namespace BipolarBusemann.Internal.Walk

/-- The dyadic-like grid `(k : ℝ≥0) / (m + 1)`. -/
def modGrid (k m : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((m : ℝ≥0) + 1)

theorem tendsto_modGrid_floor (t : ℝ≥0) :
    Tendsto (fun m : ℕ => modGrid ⌊((m : ℝ≥0) + 1) * t⌋₊ m) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hlow : ∀ m : ℕ, (t : ℝ) - 1 / ((m : ℝ) + 1) ≤ (modGrid ⌊((m : ℝ≥0) + 1) * t⌋₊ m : ℝ≥0) := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 := Nat.lt_floor_add_one (((m : ℝ≥0) + 1) * t)
    have h1' : ((m : ℝ) + 1) * (t : ℝ) < (⌊((m : ℝ≥0) + 1) * t⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    simp only [modGrid, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have hup : ∀ m : ℕ, (modGrid ⌊((m : ℝ≥0) + 1) * t⌋₊ m : ℝ≥0) ≤ (t : ℝ) := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 := Nat.floor_le (a := ((m : ℝ≥0) + 1) * t) (by positivity)
    have h1' : (⌊((m : ℝ≥0) + 1) * t⌋₊ : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
      exact_mod_cast h1
    simp only [modGrid, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [div_le_iff₀ hpos]
    linarith
  have hl : Tendsto (fun m : ℕ => (t : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    have := (tendsto_const_nhds (x := (t : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

theorem exists_measurable_modification (P : Measure Ω) (B : ι → ℝ≥0 → Ω → ℝ) [Countable ι]
    (hae : ∀ i t, AEMeasurable (B i t) P) (hcont : ∀ i ω, Continuous fun t => B i t ω) :
    ∃ (G : Set Ω) (B'' : ι → ℝ≥0 → Ω → ℝ), MeasurableSet G ∧ P Gᶜ = 0 ∧
      (∀ i t, Measurable (B'' i t)) ∧ (∀ i ω, Continuous fun t => B'' i t ω) ∧
      ∀ i t, ∀ ω ∈ G, B'' i t ω = B i t ω := by
  classical
  let B' : ι → ℝ≥0 → Ω → ℝ := fun i t => (hae i t).mk (B i t)
  let N : Set Ω := ⋃ (i : ι) (k : ℕ) (m : ℕ), {ω | B i (modGrid k m) ω ≠ B' i (modGrid k m) ω}
  have hN : P N = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun k => measure_iUnion_null fun m => ?_
    exact (hae i (modGrid k m)).ae_eq_mk
  let G : Set Ω := (toMeasurable P N)ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P N).compl
  have hG0 : P Gᶜ = 0 := by
    simp only [G, compl_compl]
    rw [measure_toMeasurable]; exact hN
  have hGN : ∀ ω ∈ G, ω ∉ N := fun ω hω hN' => hω (subset_toMeasurable P N hN')
  let B'' : ι → ℝ≥0 → Ω → ℝ := fun i t => G.indicator (B i t)
  have heq : ∀ i t, ∀ ω ∈ G, B'' i t ω = B i t ω := fun i t ω hω => Set.indicator_of_mem hω _
  refine ⟨G, B'', hGm, hG0, ?_, ?_, heq⟩
  · intro i t
    have hq : ∀ k m, Measurable (B'' i (modGrid k m)) := by
      intro k m
      have : B'' i (modGrid k m) = G.indicator (B' i (modGrid k m)) := by
        funext ω
        by_cases hω : ω ∈ G
        · have := hGN ω hω
          simp only [N, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at this
          simp only [B'', Set.indicator_of_mem hω]
          exact this i k m
        · simp [B'', hω]
      rw [this]
      exact ((hae i _).measurable_mk).indicator hGm
    refine measurable_of_tendsto_metrizable
      (f := fun m : ℕ => B'' i (modGrid ⌊((m : ℝ≥0) + 1) * t⌋₊ m)) (fun m => hq _ _) ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ G
    · simp only [B'', Set.indicator_of_mem hω]
      exact ((hcont i ω).tendsto t).comp (tendsto_modGrid_floor t)
    · simp only [B'', Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  · intro i ω
    by_cases hω : ω ∈ G
    · have : (fun t => B'' i t ω) = fun t => B i t ω := funext fun t => heq i t ω hω
      rw [this]; exact hcont i ω
    · have : (fun t => B'' i t ω) = fun _ => 0 := funext fun t => by simp [B'', hω]
      rw [this]; exact continuous_const

end BipolarBusemann.Internal.Walk
