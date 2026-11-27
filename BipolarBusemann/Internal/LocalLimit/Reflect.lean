/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Internal.Mirror.Weighted
public import BipolarBusemann.Internal.Mirror.Local
public import BipolarBusemann.Internal.Mirror.Rooted
public import BipolarBusemann.Frozen.Anchors.prop_2_11_limit
public import BipolarBusemann.Frozen.Local.LocalMap_mirror

/-!
# Reflection of the plane law (packet LL-C3, provider of `lemma_2_14`)

* `Reflect.planeLaw_univ_eq`: two measures satisfying `W.IsPlaneLaw` have the same total mass
  (the cylinders of radius `0` partition `LocalMap`).
* `Reflect.isPlaneLaw_mirror`: the mirror image of the limit plane law of `W` is a plane law for
  `W.dual` (finite mirror identity, sealed local limit, continuity of the mirror).
* `Reflect.lemma_2_14`: the anchor statement.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann

namespace Internal.LocalLimit.Reflect

open Limit

theorem measurableSet_cylinder (r : ℕ) (c : BallClass) :
    MeasurableSet {x : LocalMap | x.ball r = c} := by
  have h := borel_eq_generateFrom_cylinders
  have hm : MeasurableSet[MeasurableSpace.generateFrom
      (DirectedDistances.Probability.localCylinders (fun r (x : LocalMap) => LocalMap.ball r x))]
      {x : LocalMap | x.ball r = c} :=
    MeasurableSpace.measurableSet_generateFrom ⟨r, c, rfl⟩
  rw [← h] at hm
  exact hm

/-- Two measures satisfying `W.IsPlaneLaw` have the same total mass. -/
theorem planeLaw_univ_eq (W : Weights) {μ ν : Measure LocalMap} (hμ : W.IsPlaneLaw μ)
    (hν : W.IsPlaneLaw ν) : μ Set.univ = ν Set.univ := by
  have hU : (Set.univ : Set LocalMap) = ⋃ c : BallClass, {x : LocalMap | x.ball 0 = c} := by
    ext x; simp
  have hd : Pairwise
      (Function.onFun Disjoint fun c : BallClass => {x : LocalMap | x.ball 0 = c}) := by
    intro a b hab
    exact Set.disjoint_left.2 fun x hx hy => hab (hx.symm.trans hy)
  have key : ∀ ρ : Measure LocalMap, W.IsPlaneLaw ρ →
      ρ Set.univ = ∑' c : BallClass, W.lawZ
        {ξ : ℤ → Step | ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.ball 0 = c} := by
    intro ρ hρ
    conv_lhs => rw [hU]
    rw [measure_iUnion hd (fun c => measurableSet_cylinder 0 c)]
    exact tsum_congr fun c => hρ 0 c
  rw [key μ hμ, key ν hν]

/-- There are probability plane laws `μ0` of `W` and `μ1` of `W.dual` with `μ0.map mirror = μ1`. -/
theorem exists_planeLaws_mirror (W : Weights) :
    ∃ μ0 μ1 : ProbabilityMeasure LocalMap, W.IsPlaneLaw (μ0 : Measure LocalMap) ∧
      W.dual.IsPlaneLaw (μ1 : Measure LocalMap) ∧
      (μ0 : Measure LocalMap).map LocalMap.mirror = (μ1 : Measure LocalMap) := by
  obtain ⟨ℓ, r, hℓ, hr, n, hmono, hn, c₁, c₂, α, hc₁, hc₂, hα, hb, hb'⟩ :=
    Mirror.prop_2_11_exists_pair W
  obtain ⟨μ0, h0, H⟩ := BipolarBusemann.prop_2_11_limit W
  obtain ⟨μ1, h1, H'⟩ := BipolarBusemann.prop_2_11_limit W.dual
  obtain ⟨ν, hν, hlim⟩ := H ℓ r n hℓ hr hmono hn ⟨c₁, c₂, α, hc₁, hc₂, hα, hb⟩
  obtain ⟨ν', hν', hlim'⟩ := H' r ℓ n hr hℓ hmono hn ⟨c₁, c₂, α, hc₁, hc₂, hα, hb'⟩
  refine ⟨μ0, μ1, h0, h1, ?_⟩
  have hmeas := LocalMap.measurable_mirror
  have hconv : Tendsto (fun k => (ν k).map LocalMap.mirror) atTop
      (𝓝 (μ0.map LocalMap.mirror)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ0 hlim LocalMap.continuous_mirror
  have heq : ∀ k, (ν k).map LocalMap.mirror = ν' k := by
    intro k
    apply Subtype.ext
    change ((ν k : ProbabilityMeasure LocalMap) : Measure LocalMap).map LocalMap.mirror = _
    rw [hν k]
    exact (Mirror.lawMnRooted_dual W (n k) ℓ r).trans (hν' k).symm
  have hconv' : Tendsto ν' atTop (𝓝 (μ0.map LocalMap.mirror)) := by
    refine Tendsto.congr (fun k => heq k) hconv
  have hcyl : ∀ (r : ℕ) (c : BallClass), μ0.map LocalMap.mirror {x : LocalMap | x.ball r = c} =
      μ1 {x : LocalMap | x.ball r = c} := fun r c =>
    tendsto_nhds_unique
      (DirectedDistances.Probability.tendsto_localCylinder_of_tendsto
        (fun r (x : LocalMap) => LocalMap.ball r x) hconv' r c)
      (DirectedDistances.Probability.tendsto_localCylinder_of_tendsto
        (fun r (x : LocalMap) => LocalMap.ball r x) hlim' r c)
  have hpl : W.dual.IsPlaneLaw
      ((μ0.map LocalMap.mirror : ProbabilityMeasure LocalMap) : Measure LocalMap) := by
    intro r c
    rw [← h1 r c]
    have := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (hcyl r c)
    simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using this
  have := isPlaneLaw_unique_prob W.dual hpl h1
  have h2 := congrArg (fun t : ProbabilityMeasure LocalMap => (t : Measure LocalMap)) this
  simpa [ProbabilityMeasure.toMeasure_map] using h2

/-- Any measure with `W.IsPlaneLaw` equals the probability plane law of `prop_2_11_limit`. -/
theorem eq_of_isPlaneLaw (W : Weights) {μ0 : ProbabilityMeasure LocalMap}
    (h0 : W.IsPlaneLaw (μ0 : Measure LocalMap)) {μ : Measure LocalMap} (hμ : W.IsPlaneLaw μ) :
    μ = (μ0 : Measure LocalMap) := by
  have hu : μ Set.univ = (μ0 : Measure LocalMap) Set.univ := planeLaw_univ_eq W hμ h0
  have : IsFiniteMeasure μ := ⟨by rw [hu]; simp⟩
  exact isPlaneLaw_unique W hμ h0 hu

/-- **Lemma 2.14**: the mirror image of the `Ω` plane law is the `Ω*` plane law. -/
theorem lemma_2_14 (W : Weights) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ)
    (hμ' : W.dual.IsPlaneLaw μ') : μ.map LocalMap.mirror = μ' := by
  obtain ⟨μ0, μ1, h0, h1, hm⟩ := exists_planeLaws_mirror W
  rw [eq_of_isPlaneLaw W h0 hμ, eq_of_isPlaneLaw W.dual h1 hμ', hm]

end Internal.LocalLimit.Reflect

end BipolarBusemann

end

end
