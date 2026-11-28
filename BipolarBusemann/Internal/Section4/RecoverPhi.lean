module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverBall
public import BipolarBusemann.Internal.Transport.Phi

/-!
# Half-plane recovery (packet W1): the map `Φ̂` on `LocalMap` and its measurability

The step `ζ n` of the quadrant walk is read from a point `m : LocalMap` as follows: take the least radius `ρ`
such that some representative `B` of the ball class `m ρ` satisfies `CondH B ρ (n + 1) s` (the chain of
`n + 1` moves R3 from the root `λ_0`, then R1 at `λ_{n+1}`, is read inside the radius-`ρ` ball).

* `PhiHAt n m : Option Step`, `PhiHT : LocalMap → ℕ → Step`, `PhiHDom`, `PhiHalf : LocalMap → Option (ℕ → Step)`;
* `measurable_PhiHT`, `measurableSet_PhiHDom`: measurability (the condition only depends on `m ρ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Transport BipolarBusemann.Internal.LocalLimit.Limit

/-- The class-level condition: the chain of `n + 1` moves from the root, then the step `s` read at `λ_{n+1}`. -/
def CondN (ρ n : ℕ) (c : BallClass) (s : Step) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (B : RFMapOn D), B.cls = c ∧ CondH B ρ (n + 1) s

theorem CondN.unique {ρ n : ℕ} {c : BallClass} {s s' : Step} (h : CondN ρ n c s)
    (h' : CondN ρ n c s') : s = s' := by
  obtain ⟨D, _, _, B, hB, hc⟩ := h
  obtain ⟨D', _, _, B', hB', hc'⟩ := h'
  obtain ⟨φ⟩ := rfIso_of_cls_eq B B' (hB.trans hB'.symm)
  have := (hc.of_iso φ).2.2
  rw [hc'.2.2] at this
  exact (Option.some.inj this).symm

section

open Classical

theorem condN_ballCls_iff {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (ρ n : ℕ)
    (s : Step) : CondN ρ n (ballCls A ρ) s ↔ CondH A ρ (n + 1) s := by
  constructor
  · rintro ⟨D', _, _, B, hB, hc⟩
    obtain ⟨φ⟩ := rfIso_of_cls_eq B (A.ball ρ) hB
    exact (condH_ball_iff A ρ (n + 1) s).1 (hc.of_iso φ)
  · intro h
    exact ⟨_, inferInstance, inferInstance, A.ball ρ, rfl, (condH_ball_iff A ρ (n + 1) s).2 h⟩

end

open Classical in
/-- The step `ζ n` recovered from `m`: the value of the condition at the least radius where it holds. -/
def PhiHAt (n : ℕ) (m : LocalMap) : Option Step :=
  if h : ∃ ρ, ∃ s, CondN ρ n (m.1 ρ) s then some (Classical.choose (Nat.find_spec h)) else none

/-- Characterisation: the value `s` is read at a least radius `ρ`. -/
theorem PhiHAt_eq_some_iff (n : ℕ) (m : LocalMap) (s : Step) :
    PhiHAt n m = some s ↔ ∃ ρ, CondN ρ n (m.1 ρ) s ∧
      ∀ ρ' < ρ, ¬ ∃ s', CondN ρ' n (m.1 ρ') s' := by
  classical
  unfold PhiHAt
  constructor
  · intro h
    by_cases hex : ∃ ρ, ∃ s, CondN ρ n (m.1 ρ) s
    · simp only [hex, ↓reduceDIte] at h
      have hs := Nat.find_spec hex
      refine ⟨Nat.find hex, ?_, fun ρ' hρ' => Nat.find_min hex hρ'⟩
      rw [← Option.some.inj h]
      exact Classical.choose_spec hs
    · simp only [hex, ↓reduceDIte] at h
      exact absurd h (by simp)
  · rintro ⟨ρ, hρ, hmin⟩
    have hex : ∃ ρ, ∃ s, CondN ρ n (m.1 ρ) s := ⟨ρ, s, hρ⟩
    simp only [hex, ↓reduceDIte]
    have hf : Nat.find hex = ρ := by
      apply le_antisymm
      · exact Nat.find_min' hex ⟨s, hρ⟩
      · by_contra hlt
        exact hmin _ (not_le.1 hlt) (Nat.find_spec hex)
    congr 1
    have hs := Classical.choose_spec (Nat.find_spec hex)
    refine CondN.unique ?_ ?_ (ρ := ρ) (n := n) (c := m.1 ρ)
    · rw [← hf]; exact hs
    · exact hρ

theorem measurableSet_PhiHAt_eq_some (n : ℕ) (s : Step) :
    MeasurableSet {m : LocalMap | PhiHAt n m = some s} := by
  have : {m : LocalMap | PhiHAt n m = some s} = ⋃ ρ : ℕ, ({m : LocalMap | m.1 ρ ∈ {c | CondN ρ n c s}} ∩
      ⋂ ρ' : ℕ, ⋂ (_ : ρ' < ρ), {m : LocalMap | m.1 ρ' ∈ {c | ¬ ∃ s', CondN ρ' n c s'}}) := by
    ext m
    simp only [Set.mem_ofPred_eq, PhiHAt_eq_some_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iUnion fun ρ => (measurableSet_ball_mem ρ _).inter ?_
  exact MeasurableSet.iInter fun ρ' => MeasurableSet.iInter fun _ => measurableSet_ball_mem ρ' _

/-- The step at time `n`, with the junk value `east` outside the domain. -/
def phiHStep (n : ℕ) (m : LocalMap) : Step := (PhiHAt n m).getD Step.east

theorem measurableSet_PhiHAt_none (n : ℕ) : MeasurableSet {m : LocalMap | PhiHAt n m = none} := by
  have : {m : LocalMap | PhiHAt n m = none} = (⋃ s : Step, {m : LocalMap | PhiHAt n m = some s})ᶜ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    cases h : PhiHAt n m <;> simp
  rw [this]
  exact (MeasurableSet.iUnion fun s => measurableSet_PhiHAt_eq_some n s).compl

theorem measurable_phiHStep (n : ℕ) : Measurable (phiHStep n) := by
  apply measurable_to_countable'
  intro s
  have : phiHStep n ⁻¹' {s} = {m : LocalMap | PhiHAt n m = some s} ∪
      ({m : LocalMap | PhiHAt n m = none} ∩ {_m | s = Step.east}) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, phiHStep, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    cases h : PhiHAt n m <;> simp [eq_comm]
  rw [this]
  refine (measurableSet_PhiHAt_eq_some n s).union ((measurableSet_PhiHAt_none n).inter ?_)
  by_cases hs : s = Step.east <;> simp [hs]

/-- The recovered step sequence (junk `east` outside the domain). -/
def PhiHT (m : LocalMap) : ℕ → Step := fun n => phiHStep n m

/-- The domain of `PhiHalf`: all steps are recovered. -/
def PhiHDom : Set LocalMap := {m | ∀ n : ℕ, ∃ s, PhiHAt n m = some s}

open Classical in
/-- **The recovery map** `Φ̂ : LocalMap ⇀ (ℕ → Step)`; `none` outside the domain. -/
def PhiHalf (m : LocalMap) : Option (ℕ → Step) := if m ∈ PhiHDom then some (PhiHT m) else none

/-- `Φ̂` on optional maps. -/
def PhiHalfOpt (o : Option LocalMap) : Option (ℕ → Step) := o.bind PhiHalf

theorem measurable_PhiHT : Measurable PhiHT := measurable_pi_iff.2 fun n => measurable_phiHStep n

theorem measurableSet_PhiHDom : MeasurableSet PhiHDom := by
  have : PhiHDom = ⋂ n : ℕ, ⋃ s : Step, {m : LocalMap | PhiHAt n m = some s} := by
    ext m; simp [PhiHDom]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => measurableSet_PhiHAt_eq_some n s

theorem PhiHalf_eq_some_iff (m : LocalMap) (ζ : ℕ → Step) :
    PhiHalf m = some ζ ↔ m ∈ PhiHDom ∧ PhiHT m = ζ := by
  classical
  unfold PhiHalf
  by_cases h : m ∈ PhiHDom <;> simp [h]

theorem PhiHT_eq_of_PhiHAt {m : LocalMap} {ζ : ℕ → Step} (h : ∀ n, PhiHAt n m = some (ζ n)) :
    m ∈ PhiHDom ∧ PhiHT m = ζ := by
  refine ⟨fun n => ⟨_, h n⟩, funext fun n => ?_⟩
  simp [PhiHT, phiHStep, h n]

end BipolarBusemann.Internal.Section4.Recover

end

end
