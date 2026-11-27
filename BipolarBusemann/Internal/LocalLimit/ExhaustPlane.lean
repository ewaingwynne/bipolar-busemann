/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw
public import BipolarBusemann.Frozen.Local.instBorelSpaceLocalMap
public import BipolarBusemann.Frozen.Local.instCountableBallClass
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# The law of the whole-plane map exists (conditional on the compatibility of balls) (packet LL-B3b)

`exists_isPlaneLaw_of_compat` builds, from the almost sure exhaustion, a probability measure `μ` on
`LocalMap` with `W.IsPlaneLaw μ`.  The only hypothesis, `hcompat`, is the compatibility of the
radius-`r` and radius-`(r+1)` balls of a point of `LocalMap` (the cylinders form a basis of the
topology; the frozen docstring of `instTopologicalSpaceLocalMap` calls it "a lemma"); it is **not**
proved in this file (the helper is conditional on it and has a distinct name).  `hcompat` is
used only to identify the Borel σ-algebra of `LocalMap` with the cylinder σ-algebra.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BipolarBusemann

namespace Internal.LocalLimit.Exhaust

open Ball

/-- The cylinder event `{ξ | eventually in K, the window ball of radius r is c}`. -/
def cylF (r : ℕ) (c : BallClass) : Set (ℤ → Step) :=
  {ξ | ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ξ ∈ GEv K r ∧ BFun K r ξ = c}

theorem measurableSet_cylF (r : ℕ) (c : BallClass) : MeasurableSet (cylF r c) := by
  have : cylF r c = ⋃ K₀ : ℕ, ⋂ K : ℕ, ⋂ _ : K₀ ≤ K, (GEv K r ∩ {ξ | BFun K r ξ = c}) := by
    ext ξ; simp [cylF]
  rw [this]
  refine MeasurableSet.iUnion fun K₀ => MeasurableSet.iInter fun K => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_GEv K r).inter (measurable_BFun K r (measurableSet_singleton c))

/-- On `VertexExh`, the cylinder events of the whole-plane map are the eventual window cylinders. -/
theorem planeCyl_iff_cylF {ξ : ℤ → Step} (hV : VertexExh ξ) (r : ℕ) (c : BallClass) :
    (∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r = c) ↔ ξ ∈ cylF r c := by
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  obtain ⟨K₁, hK₁⟩ := exists_GEv_of_vertexExh hV r
  constructor
  · rintro ⟨y, hy, hyc⟩
    rw [hx] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨K₁, fun K hK => ⟨hK₁ K hK, by rw [← hyc]; exact (ballOfPlane_ball_eq ξ (hK₁ K hK) hx).symm⟩⟩
  · rintro ⟨K₀, hK⟩
    refine ⟨x, hx, ?_⟩
    have := hK (max K₀ K₁) (le_max_left _ _)
    rw [← this.2]
    exact ballOfPlane_ball_eq ξ (hK₁ _ (le_max_right _ _)) hx

/-- **Existence of the plane law**, conditional on the compatibility `hcompat` of balls. -/
theorem exists_isPlaneLaw_of_compat (W : Weights)
    (hcompat : ∀ (r : ℕ) (x y : LocalMap), x.ball (r + 1) = y.ball (r + 1) → x.ball r = y.ball r) :
    ∃ μ : Measure LocalMap, IsProbabilityMeasure μ ∧ W.IsPlaneLaw μ := by
  classical
  set P := W.lawZ with hP
  have hae := ae_vertexExh W
  set M : Set (ℤ → Step) := (toMeasurable P {ξ | ¬ VertexExh ξ})ᶜ with hM
  have hMm : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have hMP : P Mᶜ = 0 := by
    rw [hM, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hae
  have hMV : ∀ ξ ∈ M, VertexExh ξ := by
    intro ξ hξ
    by_contra hn
    exact hξ (subset_toMeasurable _ _ hn)
  have hMne : M.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : P Mᶜ = 1 := by rw [hne]; simp
    rw [hMP] at this; exact zero_ne_one this
  obtain ⟨ξ₀, hξ₀⟩ := hMne
  obtain ⟨x₀, -, -⟩ := ballOfPlane_eq_some_of_vertexExh (hMV ξ₀ hξ₀)
  let g : (ℤ → Step) → LocalMap := fun ξ =>
    if h : ξ ∈ M then (ballOfPlane_eq_some_of_vertexExh (hMV ξ h)).choose else x₀
  have hg : ∀ ξ ∈ M, ballOfPlane ξ 0 = some (g ξ) := by
    intro ξ hξ
    have : g ξ = (ballOfPlane_eq_some_of_vertexExh (hMV ξ hξ)).choose := by simp [g, hξ]
    rw [this]
    exact (ballOfPlane_eq_some_of_vertexExh (hMV ξ hξ)).choose_spec.1
  have hgc : ∀ ξ ∈ M, ∀ r c, g ξ ∈ {x : LocalMap | x.ball r = c} ↔ ξ ∈ cylF r c := by
    intro ξ hξ r c
    rw [← planeCyl_iff_cylF (hMV ξ hξ)]
    constructor
    · intro h; exact ⟨g ξ, hg ξ hξ, h⟩
    · rintro ⟨y, hy, hyc⟩
      rw [hg ξ hξ] at hy
      obtain rfl := Option.some.inj hy
      exact hyc
  have hgM : ∀ ξ, ξ ∉ M → g ξ = x₀ := fun ξ hξ => by simp [g, hξ]
  have hgm : Measurable g := by
    refine (DirectedDistances.Probability.measurable_to_localClass_iff
      (fun r (x : LocalMap) => LocalMap.ball r x) hcompat g).2 fun r c => ?_
    have : g ⁻¹' (LocalMap.ball r ⁻¹' {c}) =
        (M ∩ cylF r c) ∪ (if x₀.ball r = c then Mᶜ else ∅) := by
      ext ξ
      by_cases hξ : ξ ∈ M
      · have h1 := hgc ξ hξ r c
        simp only [Set.mem_ofPred_eq] at h1
        by_cases h0 : x₀.ball r = c
        · simp only [h0, ite_true, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
            Set.mem_inter_iff, Set.mem_compl_iff, hξ, true_and, not_true_eq_false,
            or_false]
          exact h1
        · simp only [h0, ite_false, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
            Set.mem_inter_iff, hξ, true_and, Set.mem_empty_iff_false, or_false]
          exact h1
      · have h2 := hgM ξ hξ
        by_cases h0 : x₀.ball r = c
        · simp [h0, h2, hξ]
        · simp [h0, h2, hξ]
    rw [this]
    refine (hMm.inter (measurableSet_cylF r c)).union ?_
    split_ifs
    · exact hMm.compl
    · exact MeasurableSet.empty
  have hS : ∀ r c, MeasurableSet {x : LocalMap | x.ball r = c} := fun r c =>
    (DirectedDistances.Probability.isOpen_localCylinder
      (fun r (x : LocalMap) => LocalMap.ball r x) r c).measurableSet
  refine ⟨P.map g, ⟨by rw [Measure.map_apply hgm MeasurableSet.univ]; simp⟩, fun r c => ?_⟩
  rw [Measure.map_apply hgm (hS r c)]
  have hae1 : g ⁻¹' {x : LocalMap | x.ball r = c} =ᵐ[P] cylF r c := by
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hMP] with ξ hξ
    have hξM : ξ ∈ M := by simpa using hξ
    exact propext (hgc ξ hξM r c)
  have hae2 : {ξ : ℤ → Step | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball r = c} =ᵐ[P]
      cylF r c := by
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hMP] with ξ hξ
    have hξM : ξ ∈ M := by simpa using hξ
    exact propext (planeCyl_iff_cylF (hMV ξ hξM) r c)
  rw [measure_congr hae1, measure_congr hae2]

end Internal.LocalLimit.Exhaust

end BipolarBusemann

end
