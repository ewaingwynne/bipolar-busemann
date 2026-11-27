module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Shift
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Local.LocalMap_ball
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep

/-!
# The recovery map `Phi` on `LocalMap` and its measurability (packet LL-T2)

A point of `LocalMap` is a sequence of ball classes.  The step `Phi(m)_n` is read as follows: take the least
radius `ρ` such that some representative `B` of the class `m ρ` is read well enough that the chain of `|n|`
root shifts (R3 for `n ≥ 0`, R2 for `n < 0`) followed by R1 stays inside the radius-`ρ` ball
(`Rule.CondStep`).  The value does not depend on the representative (`CondC.unique`), and the condition on
`m ρ` only is a measurable event (LOC-meas).

* `CondC`, `CondZ`: the class-level condition, for the chain of `n ∈ ℤ` moves;
* `PhiAt n m : Option Step`: the step at time `n` (`none` outside the domain);
* `PhiT : LocalMap → (ℤ → Step)`, `PhiDom`, `Phi : LocalMap → Option (ℤ → Step)`;
* `measurable_phiStep`, `measurable_PhiT`, `measurableSet_PhiDom`: measurability.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann

namespace Transport

open Internal.LocalLimit.Limit

/-- The class-level condition on the chain of `k` moves (`fw`) at radius `ρ`. -/
def CondC (fw : Bool) (ρ k : ℕ) (c : BallClass) (s : Step) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (B : RFMapOn D), B.cls = c ∧
    Rule.CondStep fw B ρ k s

theorem CondC.unique {fw : Bool} {ρ k : ℕ} {c : BallClass} {s s' : Step} (h : CondC fw ρ k c s)
    (h' : CondC fw ρ k c s') : s = s' := by
  obtain ⟨D, _, _, B, hB, hc⟩ := h
  obtain ⟨D', _, _, B', hB', hc'⟩ := h'
  obtain ⟨φ⟩ := rfIso_of_cls_eq B B' (hB.trans hB'.symm)
  have := (hc.of_iso φ).2
  rw [hc'.2] at this
  exact (Option.some.inj this).symm

section

open Classical

theorem condC_ballCls_iff {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (fw : Bool)
    (ρ k : ℕ) (s : Step) : CondC fw ρ k (ballCls A ρ) s ↔ Rule.CondStep fw A ρ k s := by
  constructor
  · rintro ⟨D', _, _, B, hB, hc⟩
    obtain ⟨φ⟩ := rfIso_of_cls_eq B (A.ball ρ) hB
    exact (Rule.condStep_ball_iff A ρ fw k s).1 (hc.of_iso φ)
  · intro h
    exact ⟨_, inferInstance, inferInstance, A.ball ρ, rfl, (Rule.condStep_ball_iff A ρ fw k s).2 h⟩

end

/-- The condition for the chain of `n ∈ ℤ` moves: `n ≥ 0` shifts forward, `n < 0` backward. -/
def CondZ (ρ : ℕ) (n : ℤ) (c : BallClass) (s : Step) : Prop :=
  if 0 ≤ n then CondC true ρ n.toNat c s else CondC false ρ (-n).toNat c s

theorem CondZ.unique {ρ : ℕ} {n : ℤ} {c : BallClass} {s s' : Step} (h : CondZ ρ n c s)
    (h' : CondZ ρ n c s') : s = s' := by
  unfold CondZ at h h'
  split_ifs at h h' <;> exact CondC.unique h h'

open Classical in
/-- The step at time `n` recovered from `m`: the value of the condition at the least radius where it holds. -/
def PhiAt (n : ℤ) (m : LocalMap) : Option Step :=
  if h : ∃ ρ, ∃ s, CondZ ρ n (m.1 ρ) s then some (Classical.choose (Nat.find_spec h)) else none

/-- Characterisation: the value `s` is read at a least radius `ρ`. -/
theorem PhiAt_eq_some_iff (n : ℤ) (m : LocalMap) (s : Step) :
    PhiAt n m = some s ↔ ∃ ρ, CondZ ρ n (m.1 ρ) s ∧
      ∀ ρ' < ρ, ¬ ∃ s', CondZ ρ' n (m.1 ρ') s' := by
  classical
  unfold PhiAt
  constructor
  · intro h
    by_cases hex : ∃ ρ, ∃ s, CondZ ρ n (m.1 ρ) s
    · simp only [hex, ↓reduceDIte] at h
      have hs := Nat.find_spec hex
      refine ⟨Nat.find hex, ?_, fun ρ' hρ' => Nat.find_min hex hρ'⟩
      rw [← Option.some.inj h]
      exact Classical.choose_spec hs
    · simp only [hex, ↓reduceDIte] at h
      exact absurd h (by simp)
  · rintro ⟨ρ, hρ, hmin⟩
    have hex : ∃ ρ, ∃ s, CondZ ρ n (m.1 ρ) s := ⟨ρ, s, hρ⟩
    simp only [hex, ↓reduceDIte]
    have hf : Nat.find hex = ρ := by
      apply le_antisymm
      · exact Nat.find_min' hex ⟨s, hρ⟩
      · by_contra hlt
        exact hmin _ (not_le.1 hlt) (Nat.find_spec hex)
    congr 1
    have hs := Classical.choose_spec (Nat.find_spec hex)
    refine CondZ.unique ?_ ?_ (ρ := ρ) (n := n) (c := m.1 ρ)
    · rw [← hf]; exact hs
    · exact hρ
  
/-! ### Measurability (LOC-meas) -/

theorem measurable_ball (ρ : ℕ) : Measurable (fun m : LocalMap => m.ball ρ) := by
  apply measurable_to_countable'
  intro c
  have h := borel_eq_generateFrom_cylinders
  have hm : MeasurableSet[MeasurableSpace.generateFrom
      (DirectedDistances.Probability.localCylinders (fun r (x : LocalMap) => LocalMap.ball r x))]
      {x : LocalMap | x.ball ρ = c} :=
    MeasurableSpace.measurableSet_generateFrom ⟨ρ, c, rfl⟩
  rw [← h] at hm
  exact hm

/-- A condition on the radius-`ρ` ball is a measurable event. -/
theorem measurableSet_ball_mem (ρ : ℕ) (S : Set BallClass) : MeasurableSet {m : LocalMap | m.1 ρ ∈ S} :=
  (measurable_ball ρ) (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] S)

theorem measurableSet_PhiAt_eq_some (n : ℤ) (s : Step) : MeasurableSet {m : LocalMap | PhiAt n m = some s} := by
  have : {m : LocalMap | PhiAt n m = some s} = ⋃ ρ : ℕ, ({m : LocalMap | m.1 ρ ∈ {c | CondZ ρ n c s}} ∩
      ⋂ ρ' : ℕ, ⋂ (_ : ρ' < ρ), {m : LocalMap | m.1 ρ' ∈ {c | ¬ ∃ s', CondZ ρ' n c s'}}) := by
    ext m
    simp only [Set.mem_ofPred_eq, PhiAt_eq_some_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iUnion fun ρ => (measurableSet_ball_mem ρ _).inter ?_
  exact MeasurableSet.iInter fun ρ' => MeasurableSet.iInter fun _ => measurableSet_ball_mem ρ' _

/-- The step at time `n`, with the junk value `east` outside the domain. -/
def phiStep (n : ℤ) (m : LocalMap) : Step := (PhiAt n m).getD Step.east

theorem measurableSet_PhiAt_none (n : ℤ) : MeasurableSet {m : LocalMap | PhiAt n m = none} := by
  have : {m : LocalMap | PhiAt n m = none} = (⋃ s : Step, {m : LocalMap | PhiAt n m = some s})ᶜ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    cases h : PhiAt n m <;> simp
  rw [this]
  exact (MeasurableSet.iUnion fun s => measurableSet_PhiAt_eq_some n s).compl

theorem measurable_phiStep (n : ℤ) : Measurable (phiStep n) := by
  apply measurable_to_countable'
  intro s
  have : phiStep n ⁻¹' {s} = {m : LocalMap | PhiAt n m = some s} ∪
      ({m : LocalMap | PhiAt n m = none} ∩ {_m | s = Step.east}) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, phiStep, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    cases h : PhiAt n m <;> simp [eq_comm]
  rw [this]
  refine (measurableSet_PhiAt_eq_some n s).union ((measurableSet_PhiAt_none n).inter ?_)
  by_cases hs : s = Step.east <;> simp [hs]

/-- The recovered step sequence (junk `east` outside the domain). -/
def PhiT (m : LocalMap) : ℤ → Step := fun n => phiStep n m

/-- The domain of `Phi`: all steps are recovered. -/
def PhiDom : Set LocalMap := {m | ∀ n : ℤ, ∃ s, PhiAt n m = some s}

open Classical in
/-- **The recovery map** `Φ : LocalMap ⇀ (ℤ → Step)`; `none` outside the domain. -/
def Phi (m : LocalMap) : Option (ℤ → Step) := if m ∈ PhiDom then some (PhiT m) else none

theorem measurable_PhiT : Measurable PhiT := measurable_pi_iff.2 fun n => measurable_phiStep n

theorem measurableSet_PhiDom : MeasurableSet PhiDom := by
  have : PhiDom = ⋂ n : ℤ, ⋃ s : Step, {m : LocalMap | PhiAt n m = some s} := by
    ext m; simp [PhiDom]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => measurableSet_PhiAt_eq_some n s

theorem Phi_eq_some_iff (m : LocalMap) (ξ : ℤ → Step) :
    Phi m = some ξ ↔ m ∈ PhiDom ∧ PhiT m = ξ := by
  classical
  unfold Phi
  by_cases h : m ∈ PhiDom <;> simp [h]

theorem PhiT_eq_of_PhiAt {m : LocalMap} {ξ : ℤ → Step} (h : ∀ n, PhiAt n m = some (ξ n)) :
    m ∈ PhiDom ∧ PhiT m = ξ := by
  refine ⟨fun n => ⟨_, h n⟩, funext fun n => ?_⟩
  simp [PhiT, phiStep, h n]

end Transport

end BipolarBusemann

end
