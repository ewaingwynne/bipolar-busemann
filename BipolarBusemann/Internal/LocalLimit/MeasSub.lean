module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# A.e. measurability of `ballOfSub` restrictions with stabilising traces (packet LL-D1)

`TraceStab μ D Dk`: the edge set `D ζ` is `μ`-a.e. the eventual value of finite-stage edge sets `Dk k ζ`
with measurable traces.  `RootStab μ ρ ρk` is the same for an optional root.  `BallSubStab` bundles
two trace families and a root.

* `exists_measurable_ballOfSub`: under `BallSubStab μ D Xm ρ ρk` there is a measurable `g` with
  `(ρ ζ).bind (ballOfSub ζ (D ζ) (Xm ζ)) = g ζ` a.e.;
* non-vacuity: `TraceStab.of_measurable` (constant families), `TraceStab.of_iUnion_mono` (increasing
  finite-stage sets, the `Reach_k` pattern), `ballSubStab_half` (the case of `ballOfHalf`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann

namespace Meas

/-- The edge set `D ζ` is a.e. the eventual value of the measurable-trace sets `Dk k ζ`. -/
structure TraceStab (μ : Measure (ℕ → Step)) (D : (ℕ → Step) → Set ℕ)
    (Dk : ℕ → (ℕ → Step) → Set ℕ) : Prop where
  meas : ∀ k e, MeasurableSet {ζ | e ∈ Dk k ζ}
  stab : ∀ e, ∀ᵐ ζ ∂μ, ∀ᶠ k in atTop, (e ∈ D ζ ↔ e ∈ Dk k ζ)

/-- The optional root `ρ ζ` is a.e. the eventual value of the measurable `ρk k ζ`. -/
structure RootStab (μ : Measure (ℕ → Step)) (ρ : (ℕ → Step) → Option ℕ)
    (ρk : ℕ → (ℕ → Step) → Option ℕ) : Prop where
  meas : ∀ k o, MeasurableSet {ζ | ρk k ζ = o}
  stab : ∀ᵐ ζ ∂μ, ∀ᶠ k in atTop, ρk k ζ = ρ ζ

/-- The stabilisation package for `fun ζ => (ρ ζ).bind (ballOfSub ζ (D ζ) (Xm ζ))`. -/
structure BallSubStab (μ : Measure (ℕ → Step)) (D Xm : (ℕ → Step) → Set ℕ)
    (ρ : (ℕ → Step) → Option ℕ) (Dk Xk : ℕ → (ℕ → Step) → Set ℕ)
    (ρk : ℕ → (ℕ → Step) → Option ℕ) : Prop where
  D : TraceStab μ D Dk
  X : TraceStab μ Xm Xk
  ρ : RootStab μ ρ ρk

/-! ### Non-vacuity -/

theorem TraceStab.of_measurable (μ : Measure (ℕ → Step)) {D : (ℕ → Step) → Set ℕ}
    (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ}) : TraceStab μ D (fun _ => D) :=
  ⟨fun _ e => hD e, fun _ => Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => Iff.rfl⟩

theorem RootStab.of_measurable (μ : Measure (ℕ → Step)) {ρ : (ℕ → Step) → Option ℕ}
    (hρ : ∀ o, MeasurableSet {ζ | ρ ζ = o}) : RootStab μ ρ (fun _ => ρ) :=
  ⟨fun _ o => hρ o, Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl⟩

/-- Increasing finite-stage sets with union `D` (the pattern `Reach_k ↑ E(M̂)`). -/
theorem TraceStab.of_iUnion_mono (μ : Measure (ℕ → Step)) {D : (ℕ → Step) → Set ℕ}
    {Dk : ℕ → (ℕ → Step) → Set ℕ} (hm : ∀ k e, MeasurableSet {ζ | e ∈ Dk k ζ})
    (hmono : ∀ ζ, Monotone fun k => Dk k ζ) (hU : ∀ ζ, D ζ = ⋃ k, Dk k ζ) :
    TraceStab μ D Dk := by
  refine ⟨hm, fun e => Filter.Eventually.of_forall fun ζ => ?_⟩
  by_cases h : e ∈ D ζ
  · obtain ⟨k0, hk0⟩ := Set.mem_iUnion.1 ((hU ζ) ▸ h)
    filter_upwards [eventually_ge_atTop k0] with k hk
    exact ⟨fun _ => hmono ζ hk hk0, fun _ => h⟩
  · refine Filter.Eventually.of_forall fun k => ⟨fun h' => absurd h' h, fun h' => absurd ?_ h⟩
    rw [hU ζ]; exact Set.mem_iUnion.2 ⟨k, h'⟩

/-- The package for `ballOfHalf`: `D = univ`, `Xm = ∅`, root `lamId ζ 0`. -/
theorem ballSubStab_half (μ : Measure (ℕ → Step)) :
    BallSubStab μ (fun _ => Set.univ) (fun _ => ∅) (fun ζ => some (lamId ζ 0))
      (fun _ _ => Set.univ) (fun _ _ => ∅) (fun _ ζ => some (lamId ζ 0)) := by
  refine ⟨TraceStab.of_measurable μ (fun e => MeasurableSet.univ),
    TraceStab.of_measurable μ (fun e => MeasurableSet.empty), ?_⟩
  refine ⟨fun k o => ?_, Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl⟩
  show MeasurableSet {ζ : ℕ → Step | some (stageN (fun _ => Step.east) 0).active = o}
  exact MeasurableSet.const _

/-! ### The criterion -/

variable {μ : Measure (ℕ → Step)} {D Xm : (ℕ → Step) → Set ℕ} {ρ : (ℕ → Step) → Option ℕ}
  {Dk Xk : ℕ → (ℕ → Step) → Set ℕ} {ρk : ℕ → (ℕ → Step) → Option ℕ}

/-- The eventual set of a family with measurable traces. -/
def evSet (Dk : ℕ → (ℕ → Step) → Set ℕ) (ζ : ℕ → Step) : Set ℕ := {e | ∀ᶠ k in atTop, e ∈ Dk k ζ}

theorem measurableSet_evSet (h : ∀ k e, MeasurableSet {ζ | e ∈ Dk k ζ}) (e : ℕ) :
    MeasurableSet {ζ | e ∈ evSet Dk ζ} :=
  measurableSet_eventually fun k => h k e

theorem TraceStab.ae_eq_evSet (h : TraceStab μ D Dk) : ∀ᵐ ζ ∂μ, D ζ = evSet Dk ζ := by
  have := ae_all_iff.2 h.stab
  filter_upwards [this] with ζ hζ
  ext e
  simp only [evSet, Set.mem_setOf_eq]
  have := hζ e
  constructor
  · intro he; filter_upwards [this] with k hk using hk.1 he
  · intro he
    obtain ⟨k, h1, h2⟩ := (this.and he).exists
    exact h1.2 h2

/-- The eventual optional root. -/
def evRoot (ρk : ℕ → (ℕ → Step) → Option ℕ) (ζ : ℕ → Step) : Option ℕ :=
  (Meas.ecLim (fun k => ρk k) ζ).getD none

theorem RootStab.ae_eq_evRoot (h : RootStab μ ρ ρk) : ∀ᵐ ζ ∂μ, ρ ζ = evRoot ρk ζ := by
  filter_upwards [h.stab] with ζ hζ
  simp [evRoot, Meas.ecLim_eq_some hζ]

/-- The measurable version. -/
def ballSubMeas (Dk Xk : ℕ → (ℕ → Step) → Set ℕ) (ρk : ℕ → (ℕ → Step) → Option ℕ)
    (ζ : ℕ → Step) : Option LocalMap :=
  (evRoot ρk ζ).bind fun e => ballOfSub ζ (evSet Dk ζ) (evSet Xk ζ) e

theorem measurable_ballSubMeas (hD : ∀ k e, MeasurableSet {ζ | e ∈ Dk k ζ})
    (hX : ∀ k e, MeasurableSet {ζ | e ∈ Xk k ζ}) (hρ : ∀ k o, MeasurableSet {ζ | ρk k ζ = o}) :
    Measurable (ballSubMeas Dk Xk ρk) := by
  have hroot : ∀ o, MeasurableSet {ζ | evRoot ρk ζ = some o} := by
    intro o
    have : {ζ | evRoot ρk ζ = some o} = {ζ | Meas.ecLim (fun k => ρk k) ζ = some (some o)} := by
      ext ζ
      simp only [Set.mem_setOf_eq, evRoot]
      cases h : Meas.ecLim (fun k => ρk k) ζ with
      | none => simp
      | some b => simp
    rw [this]
    exact Meas.measurableSet_ecLim_eq (fun k b => hρ k b) _
  have hnone : MeasurableSet {ζ | evRoot ρk ζ = none} := by
    have : {ζ | evRoot ρk ζ = none} = (⋃ o : ℕ, {ζ | evRoot ρk ζ = some o})ᶜ := by
      ext ζ
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h o ho; rw [h] at ho; exact absurd ho (by simp)
      · intro h
        by_contra hn
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
        exact h o ho
    rw [this]; exact (MeasurableSet.iUnion hroot).compl
  have hn : ∀ n : ℕ, Measurable fun ζ => ballOfSub ζ (evSet Dk ζ) (evSet Xk ζ) n := fun n =>
    measurable_ballOfSub (ρ := fun _ => n) (measurableSet_evSet hD) (measurableSet_evSet hX)
      measurable_const
  intro S hS
  have : ballSubMeas Dk Xk ρk ⁻¹' S =
      (⋃ n : ℕ, {ζ | evRoot ρk ζ = some n} ∩ (fun ζ => ballOfSub ζ (evSet Dk ζ) (evSet Xk ζ) n) ⁻¹' S) ∪
        ({ζ | evRoot ρk ζ = none} ∩ {_ζ | (none : Option LocalMap) ∈ S}) := by
    ext ζ
    simp only [ballSubMeas, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    cases h : evRoot ρk ζ with
    | none => simp
    | some n => simp
  rw [this]
  exact (MeasurableSet.iUnion fun n => (hroot n).inter (hn n hS)).union
    (hnone.inter (MeasurableSet.const _))

/-- **A.e. measurability of `ballOfSub` restrictions.**  Under the stabilisation package the map
`ζ ↦ (ρ ζ).bind (ballOfSub ζ (D ζ) (Xm ζ))` agrees a.e. with a measurable map. -/
theorem exists_measurable_ballOfSub (h : BallSubStab μ D Xm ρ Dk Xk ρk) :
    ∃ g : (ℕ → Step) → Option LocalMap, Measurable g ∧
      ∀ᵐ ζ ∂μ, (ρ ζ).bind (fun e => ballOfSub ζ (D ζ) (Xm ζ) e) = g ζ := by
  refine ⟨ballSubMeas Dk Xk ρk, measurable_ballSubMeas h.D.meas h.X.meas h.ρ.meas, ?_⟩
  filter_upwards [h.D.ae_eq_evSet, h.X.ae_eq_evSet, h.ρ.ae_eq_evRoot] with ζ h1 h2 h3
  simp only [ballSubMeas, h1, h2, h3]

/-- `ballOfHalf` is a special case (and in fact measurable everywhere, `measurable_ballOfHalf`). -/
theorem exists_measurable_ballOfHalf (μ : Measure (ℕ → Step)) :
    ∃ g : (ℕ → Step) → Option LocalMap, Measurable g ∧ ∀ᵐ ζ ∂μ, ballOfHalf ζ = g ζ := by
  obtain ⟨g, hg, hae⟩ := exists_measurable_ballOfSub (ballSubStab_half μ)
  exact ⟨g, hg, hae⟩

end Meas

end BipolarBusemann

end
