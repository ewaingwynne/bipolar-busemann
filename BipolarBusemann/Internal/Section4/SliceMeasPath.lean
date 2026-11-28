module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceMeasGen
public import BipolarBusemann.Internal.Section4.SliceMeasRegion
public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt

/-!
# C3b-factor: `qSideMap` and `sliceG` are measurable functions of the walk and of the geodesics

Everything in `qSideMap` and `sliceG` that is not the (a.s. unique) q-most geodesic is a measurable
function of the walk and of the paths:

* `sideOfPath ζ p side`, the body of `qSideMap`, and `sliceOfPaths ζ p q`, the body of `sliceG`;
* `measurable_sideOfPath_gen`, `measurable_sliceOfPaths_gen`: measurable in `(ω ↦ w ω, p ω, q ω)`;
* `coalescence_eq_some_iff`, `measurableSet_coalescence_eq`: the componentwise-smallest coalescence pair
  is a measurable function of the pair of paths;
* `qSideMap_eq_sideOfPath`, `sliceG_eq_sliceOfPaths`: unfolding at a path pair.

The remaining input of the a.e. measurability of `qSideMap`, `sliceG` along `shiftSeq ξ 0` is a measurable
version of `qGeod` (`QGeodMeasAE`); `aemeasurable_qSideMap_shift`, `aemeasurable_sliceG_shift` are
conditional on it.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The body of `qSideMap` once the geodesic `p` is fixed. -/
def sideOfPath (ζ : ℕ → Step) (p : ℕ → ℕ) (side : Bool) : Option LocalMap :=
  ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0)

/-- The body of `sliceG` once the geodesics `p`, `q` are fixed. -/
def sliceOfPaths (ζ : ℕ → Step) (p q : ℕ → ℕ) : Option MapWM :=
  (coalescence? p q).bind fun θ =>
    sliceMap ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (2 * p 0)

theorem qSideMap_eq_sideOfPath {left : Bool} {X : XDPKind} {side : Bool} {ζ : ℕ → Step} {k : ℤ}
    {p : ℕ → ℕ} (h : qGeod left X ζ k = some p) : qSideMap left X side ζ k = sideOfPath ζ p side := by
  simp [qSideMap, h, sideOfPath]

theorem sliceG_eq_sliceOfPaths {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {k : ℤ} {p q : ℕ → ℕ}
    (hp : qGeod left X ζ (k - 1) = some p) (hq : qGeod left X ζ k = some q) :
    sliceG left X ζ k = sliceOfPaths ζ p q := by
  simp [sliceG, hp, hq, sliceOfPaths]

/-! ### Coalescence -/

theorem coalescence_eq_some_iff (p q : ℕ → ℕ) (θ : ℕ × ℕ) :
    coalescence? p q = some θ ↔ (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by
  classical
  unfold coalescence?
  by_cases hex : ∃ θ : ℕ × ℕ, (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2
  · simp only [hex, ↓reduceDIte]
    constructor
    · intro h
      have : hex.choose = θ := Option.some.inj h
      rw [← this]; exact hex.choose_spec
    · rintro ⟨h1, h2⟩
      have a := hex.choose_spec.2 θ h1
      have b := h2 _ hex.choose_spec.1
      exact congrArg some (Prod.ext (le_antisymm a.1 b.1) (le_antisymm a.2 b.2))
  · simp only [hex, ↓reduceDIte]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd ⟨θ, h⟩ hex

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_coalescence_eq {p q : Ω → ℕ → ℕ} (hp : Measurable p) (hq : Measurable q)
    (θ : ℕ × ℕ) : MeasurableSet {ω | coalescence? (p ω) (q ω) = some θ} := by
  have hpt : ∀ a b : ℕ, MeasurableSet {ω | ∀ t, p ω (t + a) = q ω (t + b)} := by
    intro a b
    have : {ω | ∀ t, p ω (t + a) = q ω (t + b)} = ⋂ t : ℕ, {ω | p ω (t + a) = q ω (t + b)} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun t => ?_
    exact measurableSet_eq_fun ((measurable_pi_apply (t + a)).comp hp)
      ((measurable_pi_apply (t + b)).comp hq)
  have : {ω | coalescence? (p ω) (q ω) = some θ} =
      {ω | ∀ t, p ω (t + θ.1) = q ω (t + θ.2)} ∩
        ⋂ θ' : ℕ × ℕ, ({ω | ∀ t, p ω (t + θ'.1) = q ω (t + θ'.2)}ᶜ ∪ {_ω | θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2}) := by
    ext ω
    simp only [coalescence_eq_some_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun θ' => by
        by_cases h : ∀ t, p ω (t + θ'.1) = q ω (t + θ'.2)
        · exact Or.inr (h2 θ' h)
        · exact Or.inl h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun θ' h => (h2 θ').resolve_left (fun hh => hh h)⟩
  rw [this]
  exact (hpt _ _).inter (MeasurableSet.iInter fun θ' => (hpt _ _).compl.union (MeasurableSet.const _))

/-- Binding a measurable family indexed by the coalescence pair is measurable. -/
theorem measurable_bind_coalescence {p q : Ω → ℕ → ℕ} (hp : Measurable p) (hq : Measurable q)
    {F : ℕ × ℕ → Ω → Option MapWM} (hF : ∀ θ, Measurable (F θ)) :
    Measurable fun ω => (coalescence? (p ω) (q ω)).bind fun θ => F θ ω := by
  refine measurable_to_countable' (fun y => ?_)
  have hnone : MeasurableSet {ω | coalescence? (p ω) (q ω) = none} := by
    have : {ω | coalescence? (p ω) (q ω) = none} =
        (⋃ θ : ℕ × ℕ, {ω | coalescence? (p ω) (q ω) = some θ})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h θ hθ; rw [h] at hθ; exact absurd hθ (by simp)
      · intro h
        cases hh : coalescence? (p ω) (q ω) with
        | none => rfl
        | some θ => exact absurd hh (h θ)
    rw [this]
    exact (MeasurableSet.iUnion fun θ => measurableSet_coalescence_eq hp hq θ).compl
  have : (fun ω => (coalescence? (p ω) (q ω)).bind fun θ => F θ ω) ⁻¹' {y} =
      (⋃ θ : ℕ × ℕ, {ω | coalescence? (p ω) (q ω) = some θ} ∩ F θ ⁻¹' {y}) ∪
        ({ω | coalescence? (p ω) (q ω) = none} ∩ {_ω | none = y}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases h : coalescence? (p ω) (q ω) with
    | none => simp
    | some θ => simp
  rw [this]
  exact (MeasurableSet.iUnion fun θ =>
    (measurableSet_coalescence_eq hp hq θ).inter (hF θ (measurableSet_singleton y))).union
    (hnone.inter (MeasurableSet.const _))

variable {w : Ω → ℕ → Step}

theorem measurable_sideOfPath_gen (hw : Measurable w) {p : Ω → ℕ → ℕ} (hp : Measurable p)
    (side : Bool) : Measurable fun ω => sideOfPath (w ω) (p ω) side :=
  measurable_ballOfSub_gen w hw (D := fun ω => SideEdgesHalf (w ω) (Set.range (p ω)) side)
    (Xm := fun _ => ∅) (ρ := fun ω => p ω 0)
    (measurableSet_sideEdgesHalf_gen hw (measurableSet_range_gen hp) side)
    (fun _ => MeasurableSet.empty) ((measurable_pi_apply 0).comp hp)

theorem measurable_sliceOfPaths_gen (hw : Measurable w) {p q : Ω → ℕ → ℕ} (hp : Measurable p)
    (hq : Measurable q) : Measurable fun ω => sliceOfPaths (w ω) (p ω) (q ω) := by
  refine measurable_bind_coalescence hp hq (fun θ => ?_)
  have hR : ∀ f, MeasurableSet {ω | f ∈ RightFacesHalf (w ω) (Set.range (p ω)) ∩
      LeftFacesHalf (w ω) (Set.range (q ω))} := fun f =>
    (measurableSet_rightFacesHalf_gen hw (measurableSet_range_gen hp) f).inter
      (measurableSet_leftFacesHalf_gen hw (measurableSet_range_gen hq) f)
  have hinit : ∀ (r : Ω → ℕ → ℕ), Measurable r → ∀ (n e : ℕ),
      MeasurableSet {ω | ∃ t < n, r ω t = e} := by
    intro r hr n e
    have : {ω | ∃ t < n, r ω t = e} = ⋃ t ∈ Finset.range n, {ω | r ω t = e} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun t _ =>
      (measurable_pi_apply t |>.comp hr) (measurableSet_singleton e)
  refine measurable_sliceMap_gen w hw p q (fun _ => θ)
    (fun ω => RightFacesHalf (w ω) (Set.range (p ω)) ∩ LeftFacesHalf (w ω) (Set.range (q ω)))
    (fun ω => 2 * p ω 0) (fun e => ?_) (measurable_const.mul ((measurable_pi_apply 0).comp hp))
  have : {ω | e ∈ ({e | ∃ t < θ.1, p ω t = e} ∪ {e | ∃ t < θ.2, q ω t = e} ∪
      {e | ∃ f ∈ RightFacesHalf (w ω) (Set.range (p ω)) ∩ LeftFacesHalf (w ω) (Set.range (q ω)),
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} : Set ℕ)} =
      ({ω | ∃ t < θ.1, p ω t = e} ∪ {ω | ∃ t < θ.2, q ω t = e}) ∪
      {ω | ∃ f ∈ RightFacesHalf (w ω) (Set.range (p ω)) ∩ LeftFacesHalf (w ω) (Set.range (q ω)),
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [this]
  exact ((hinit p hp _ e).union (hinit q hq _ e)).union
    (measurableSet_bordering_gen hw (F := fun ω => RightFacesHalf (w ω) (Set.range (p ω)) ∩
      LeftFacesHalf (w ω) (Set.range (q ω))) hR e)

end Meas

/-! ### Conditional on a measurable version of `qGeod` -/

/-- A measurable version of the q-most geodesic from `x_k` along `shiftSeq ξ 0`: a measurable path-valued
function that is almost surely the unique q-most geodesic. -/
def QGeodMeasAE (μ : Measure (ℤ → Step)) (X : XDPKind) (left : Bool) (k : ℤ) : Prop :=
  ∃ g : (ℤ → Step) → ℕ → ℕ, Measurable g ∧ ∀ᵐ ξ ∂μ, qGeod left X (shiftSeq ξ 0) k = some (g ξ)

theorem aemeasurable_qSideMap_shift {μ : Measure (ℤ → Step)} {X : XDPKind} {left : Bool} {k : ℤ}
    (h : QGeodMeasAE μ X left k) (side : Bool) :
    AEMeasurable (fun ξ : ℤ → Step => qSideMap left X side (shiftSeq ξ 0) k) μ := by
  obtain ⟨g, hg, hae⟩ := h
  refine ⟨fun ξ => sideOfPath (shiftSeq ξ 0) (g ξ) side,
    measurable_sideOfPath_gen (measurable_shiftSeq 0) hg side, ?_⟩
  filter_upwards [hae] with ξ hξ
  exact qSideMap_eq_sideOfPath hξ

theorem aemeasurable_sliceG_shift {μ : Measure (ℤ → Step)} {X : XDPKind} {left : Bool} {k : ℤ}
    (h₁ : QGeodMeasAE μ X left (k - 1)) (h₂ : QGeodMeasAE μ X left k) :
    AEMeasurable (fun ξ : ℤ → Step => sliceG left X (shiftSeq ξ 0) k) μ := by
  obtain ⟨g₁, hg₁, hae₁⟩ := h₁
  obtain ⟨g₂, hg₂, hae₂⟩ := h₂
  refine ⟨fun ξ => sliceOfPaths (shiftSeq ξ 0) (g₁ ξ) (g₂ ξ),
    measurable_sliceOfPaths_gen (measurable_shiftSeq 0) hg₁ hg₂, ?_⟩
  filter_upwards [hae₁, hae₂] with ξ h1 h2
  exact sliceG_eq_sliceOfPaths h1 h2

end BipolarBusemann.Internal.Section4
