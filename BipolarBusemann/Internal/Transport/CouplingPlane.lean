module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.ExhaustPlane
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Frozen.Local.Weights_IsPlaneLaw

/-!
# A measurable version of the plane map (packet LL-T3, coupling)

* `ballOfPlane_eq_of_cylF`: if every radius-`r` ball of `m` is the eventual window ball of `ξ`, then
  `ballOfPlane ξ 0 = some m`;
* `exists_measurable_plane`: there is a measurable `g : (ℤ → Step) → LocalMap` with
  `ballOfPlane ξ 0 = some (g ξ)` almost surely;
* `isPlaneLaw_map`: the image of `W.lawZ` under such a `g` is a plane law of `W`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BipolarBusemann

namespace Transport

open Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust Internal.LocalLimit.Limit

/-- If every ball of `m` is the eventual window ball of `ξ`, then `m` is the plane map of `ξ`. -/
theorem ballOfPlane_eq_of_cylF {ξ : ℤ → Step} {m : LocalMap}
    (h : ∀ r, ξ ∈ cylF r (m.1 r)) : ballOfPlane ξ 0 = some m := by
  classical
  have hR : ∀ r, ∃ K₀, ∀ K, K₀ ≤ K → ξ ∈ GEv K r ∧ BFun K r ξ = m.1 r := fun r => h r
  have hpt : ∀ r c, (∀ᶠ a in atBot, ∀ᶠ k in atTop,
      IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (0 - a).toNat) c) ↔
      c = m.1 r := by
    intro r c
    obtain ⟨K₀, hK₀⟩ := hR r
    obtain ⟨hG, hB⟩ := hK₀ K₀ le_rfl
    rw [eventually_iff_of_GEv ξ hG c, hB]
  have hex : ∃! y : LocalMap, ∀ r, (∀ᶠ a in atBot, ∀ᶠ k in atTop,
      IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (0 - a).toNat) (y.1 r)) := by
    refine ⟨m, fun r => (hpt r _).2 rfl, fun y hy => ?_⟩
    apply Subtype.ext
    funext r
    exact (hpt r _).1 (hy r)
  unfold ballOfPlane localOfRel
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hex.unique hex.choose_spec.1 (fun r => (hpt r _).2 rfl)

/-- A measurable version of the plane map. -/
theorem exists_measurable_plane (W : Weights) :
    ∃ g : (ℤ → Step) → LocalMap, Measurable g ∧ ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 = some (g ξ) := by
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
      (fun r (x : LocalMap) => LocalMap.ball r x) localMap_ball_compat g).2 fun r c => ?_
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
  refine ⟨g, hgm, ?_⟩
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hMP] with ξ hξ
  exact hg ξ (by simpa using hξ)

theorem measurableSet_ball_eq (r : ℕ) (c : BallClass) : MeasurableSet {x : LocalMap | x.ball r = c} :=
  (DirectedDistances.Probability.isOpen_localCylinder
    (fun r (x : LocalMap) => LocalMap.ball r x) r c).measurableSet

/-- The image of `W.lawZ` under a measurable version of the plane map is a plane law. -/
theorem isPlaneLaw_map (W : Weights) {g : (ℤ → Step) → LocalMap} (hg : Measurable g)
    (hae : ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 = some (g ξ)) : W.IsPlaneLaw (W.lawZ.map g) := by
  intro r c
  rw [Measure.map_apply hg (measurableSet_ball_eq r c)]
  apply measure_congr
  filter_upwards [hae] with ξ hξ
  apply propext
  constructor
  · intro h
    exact ⟨g ξ, hξ, h⟩
  · rintro ⟨y, hy, hyc⟩
    rw [hξ] at hy
    obtain rfl := Option.some.inj hy
    exact hyc

end Transport

end BipolarBusemann

end
