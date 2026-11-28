module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.MeasEC
public import BipolarBusemann.Internal.LocalLimit.MeasKSub
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Local.ballOfHalf
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep

/-!
# Measurability of `ballOfSub` and `ballOfHalf` (packet LL-D1)

For measurable edge-set traces `D`, `Xm` and a measurable root `ρ`, the map
`ζ ↦ ballOfSub ζ (D ζ) (Xm ζ) (ρ ζ)` into `Option LocalMap` is measurable (`measurable_ballOfSub`), and in
particular `ballOfHalf` is (`measurable_ballOfHalf`).

Approach: the radius-`r` readings `IsBallAtSub r (stageN ζ k) (D ζ) (Xm ζ) (2 * ρ ζ) c` form measurable sets
(the stage `stageN ζ k` depends on `ζ 0, …, ζ (k-1)` only, and `IsBallAtSub` on finite traces of `D`, `Xm`),
functional in `c` by uniqueness of `KSub` witnesses; apply the EC lemma `measurable_ballLim`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann

namespace Meas

/-- The stage `stageN ζ k` depends only on `ζ 0, …, ζ (k-1)`. -/
theorem stageN_congr {ζ ζ' : ℕ → Step} {k : ℕ} (h : ∀ i, i < k → ζ i = ζ' i) :
    stageN ζ k = stageN ζ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (stageN ζ k).step (ζ k) = (stageN ζ' k).step (ζ' k)
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- If `Φ s` is measurable for every state `s`, so is `{ζ | Φ (stageN ζ k) ζ}`. -/
theorem measurableSet_stage_dep (Φ : KState → (ℕ → Step) → Prop)
    (hΦ : ∀ s, MeasurableSet {ζ | Φ s ζ}) (k : ℕ) : MeasurableSet {ζ | Φ (stageN ζ k) ζ} := by
  let ext : (Fin k → Step) → ℕ → Step := fun a i => if h : i < k then a ⟨i, h⟩ else Step.east
  have hr : Measurable fun ζ : ℕ → Step => fun i : Fin k => ζ i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have : {ζ | Φ (stageN ζ k) ζ} =
      ⋃ a : Fin k → Step, {ζ | (fun i : Fin k => ζ i) = a} ∩ {ζ | Φ (stageN (ext a) k) ζ} := by
    ext ζ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun i => ζ i, rfl, ?_⟩
      have : stageN (ext fun i : Fin k => ζ i) k = stageN ζ k :=
        stageN_congr fun i hi => by simp [ext, hi]
      rw [this]; exact h
    · rintro ⟨a, rfl, h⟩
      have : stageN (ext fun i : Fin k => ζ i) k = stageN ζ k :=
        stageN_congr fun i hi => by simp [ext, hi]
      rw [this] at h; exact h
  rw [this]
  exact MeasurableSet.iUnion fun a => (hr (measurableSet_singleton a)).inter (hΦ _)

section Traces

variable {D Xm : (ℕ → Step) → Set ℕ} {ρ : (ℕ → Step) → ℕ}

/-- The finite trace of `D` below `L` is measurable. -/
theorem measurable_trace (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ}) (L : ℕ) :
    Measurable fun ζ : ℕ → Step => fun i : Fin L => decide ((i : ℕ) ∈ D ζ) :=
  measurable_pi_iff.2 fun i => measurable_to_bool (by
    have : (fun ζ : ℕ → Step => decide ((i : ℕ) ∈ D ζ)) ⁻¹' {true} = {ζ | (i : ℕ) ∈ D ζ} := by
      ext ζ; simp
    rw [this]; exact hD _)

/-- The set `T_s`: the radius-`r` ball of the restriction of a fixed state `s` is `c`. -/
theorem measurableSet_fixedState (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ})
    (hX : ∀ e, MeasurableSet {ζ | e ∈ Xm ζ}) (hρ : Measurable ρ) (s : KState) (r : ℕ)
    (c : BallClass) :
    MeasurableSet {ζ | IsBallAtSub r s (D ζ) (Xm ζ) (2 * ρ ζ) c} := by
  classical
  set L := s.E.length with hL
  let pat : (ℕ → Step) → (Fin L → Bool) × (Fin L → Bool) × ℕ := fun ζ =>
    (fun i : Fin L => decide ((i : ℕ) ∈ D ζ), fun i : Fin L => decide ((i : ℕ) ∈ Xm ζ), ρ ζ)
  have hpat : Measurable pat :=
    (measurable_trace hD L).prodMk ((measurable_trace hX L).prodMk hρ)
  let tr : (Fin L → Bool) → Set ℕ := fun u => {e | ∃ h : e < L, u ⟨e, h⟩ = true}
  let Q : (Fin L → Bool) × (Fin L → Bool) × ℕ → Prop := fun p =>
    IsBallAtSub r s (tr p.1) (tr p.2.1) (2 * p.2.2) c
  have : {ζ | IsBallAtSub r s (D ζ) (Xm ζ) (2 * ρ ζ) c} = pat ⁻¹' {p | Q p} := by
    ext ζ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Q, pat]
    refine isBallAtSub_congr (r0 := 2 * ρ ζ) ?_ ?_ r c
    · intro e he; have hh : e < L := he; simp [tr, hh]
    · intro e he; have hh : e < L := he; simp [tr, hh]
  rw [this]
  exact hpat (Set.to_countable _).measurableSet

/-- The radius-`r` readings of the stages are measurable. -/
theorem measurableSet_reading (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ})
    (hX : ∀ e, MeasurableSet {ζ | e ∈ Xm ζ}) (hρ : Measurable ρ) (k r : ℕ) (c : BallClass) :
    MeasurableSet {ζ | IsBallAtSub r (stageN ζ k) (D ζ) (Xm ζ) (2 * ρ ζ) c} :=
  measurableSet_stage_dep (fun s ζ => IsBallAtSub r s (D ζ) (Xm ζ) (2 * ρ ζ) c)
    (fun s => measurableSet_fixedState hD hX hρ s r c) k

/-- The reading family of `ballOfSub`. -/
def subReading (D Xm : (ℕ → Step) → Set ℕ) (ρ : (ℕ → Step) → ℕ) (k r : ℕ) (c : BallClass) :
    Set (ℕ → Step) :=
  {ζ | IsBallAtSub r (stageN ζ k) (D ζ) (Xm ζ) (2 * ρ ζ) c}

theorem subReading_functional (D Xm : (ℕ → Step) → Set ℕ) (ρ : (ℕ → Step) → ℕ) :
    PFunctional (subReading D Xm ρ) := fun _ _ _ _ _ h h' => isBallAtSub_unique h h'

theorem ballOfSub_eq_ballLim (ζ : ℕ → Step) :
    ballOfSub ζ (D ζ) (Xm ζ) (ρ ζ) = ballLim (subReading D Xm ρ) ζ := rfl

/-- **`ballOfSub` is measurable** when the traces of `D`, `Xm` and the root are. -/
theorem measurable_ballOfSub (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ})
    (hX : ∀ e, MeasurableSet {ζ | e ∈ Xm ζ}) (hρ : Measurable ρ) :
    Measurable fun ζ => ballOfSub ζ (D ζ) (Xm ζ) (ρ ζ) :=
  measurable_ballLim (measurableSet_reading hD hX hρ) (subReading_functional D Xm ρ)

end Traces

/-- **`ballOfHalf` is measurable** on `ℕ → Step`. -/
theorem measurable_ballOfHalf : Measurable ballOfHalf := by
  have hρ : Measurable fun ζ : ℕ → Step => lamId ζ 0 := by
    have : (fun ζ : ℕ → Step => lamId ζ 0) = fun _ => (stageN (fun _ => Step.east) 0).active := by
      funext ζ; rfl
    rw [this]; exact measurable_const
  exact measurable_ballOfSub (D := fun _ => Set.univ) (Xm := fun _ => ∅) (ρ := fun ζ => lamId ζ 0)
    (fun e => MeasurableSet.univ) (fun e => MeasurableSet.empty) hρ

end Meas

end BipolarBusemann

end
