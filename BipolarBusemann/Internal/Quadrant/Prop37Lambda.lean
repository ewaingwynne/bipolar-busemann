/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Maps.instCountableMapWM
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap

/-!
# Prop 3.7, a measurable limit map into `Option LocalMap` (packet G6b; G5)

For any family `g r : Option MapWM → Option BallClass` of partial "ball readings" of finite sides,
`lamLim g` sends a sequence `σ` of finite sides to the point `y` of `LocalMap` such that for every `r`
the defined readings `g r (σ s)` are eventually equal to the radius-`r` ball of `y` and occur
infinitely often (and to `none` if there is no such point).  It is measurable
(`measurable_lamLim`), by the cylinder pattern of `Phi.measurable_ball`.
-/

@[expose] public section

noncomputable section

open scoped Classical
open Filter MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable (g : ℕ → Option MapWM → Option BallClass)

/-- `y` is the limit of the ball readings of the sequence `σ`. -/
def LimOf (σ : ℕ → Option MapWM) (y : LocalMap) : Prop :=
  ∀ r, (∀ᶠ s in atTop, ∀ c, g r (σ s) = some c → c = y.1 r) ∧
    ∃ᶠ s in atTop, g r (σ s) = some (y.1 r)

variable {g}

theorem LimOf.unique {σ : ℕ → Option MapWM} {y y' : LocalMap} (h : LimOf g σ y)
    (h' : LimOf g σ y') : y = y' := by
  apply Subtype.ext
  funext r
  obtain ⟨s, h1, h2⟩ := ((h' r).1.and_frequently (h r).2).exists
  exact h1 _ h2

variable (g)

/-- The limit of the ball readings, if there is one. -/
def lamLim (σ : ℕ → Option MapWM) : Option LocalMap :=
  if h : ∃ y, LimOf g σ y then some h.choose else none

variable {g}

theorem lamLim_eq_some {σ : ℕ → Option MapWM} {y : LocalMap} (h : LimOf g σ y) :
    lamLim g σ = some y := by
  have hex : ∃ y, LimOf g σ y := ⟨y, h⟩
  unfold lamLim
  rw [dif_pos hex]
  congr 1
  exact LimOf.unique hex.choose_spec h

theorem lamLim_eq_none {σ : ℕ → Option MapWM} (h : ¬ ∃ y, LimOf g σ y) : lamLim g σ = none := by
  unfold lamLim
  rw [dif_neg h]

/-- The defined readings are eventually `c`. -/
def EvRead (g : ℕ → Option MapWM → Option BallClass) (r : ℕ) (c : BallClass) :
    Set (ℕ → Option MapWM) := {σ | ∀ᶠ s in atTop, ∀ c', g r (σ s) = some c' → c' = c}

/-- The reading `c` occurs infinitely often. -/
def FrRead (g : ℕ → Option MapWM → Option BallClass) (r : ℕ) (c : BallClass) :
    Set (ℕ → Option MapWM) := {σ | ∃ᶠ s in atTop, g r (σ s) = some c}

theorem measurableSet_evRead (g : ℕ → Option MapWM → Option BallClass) (r : ℕ) (c : BallClass) :
    MeasurableSet (EvRead g r c) := by
  have : EvRead g r c = ⋃ N : ℕ, ⋂ s : ℕ, ⋂ (_ : N ≤ s),
      {σ : ℕ → Option MapWM | ∀ c', g r (σ s) = some c' → c' = c} := by
    ext σ
    simp only [EvRead, Set.mem_setOf_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  have h : MeasurableSet[(⊤ : MeasurableSpace (Option MapWM))]
      {o : Option MapWM | ∀ c', g r o = some c' → c' = c} := MeasurableSpace.measurableSet_top
  have h2 := (measurable_pi_apply (X := fun _ : ℕ => Option MapWM) s) h
  exact h2

theorem measurableSet_frRead (g : ℕ → Option MapWM → Option BallClass) (r : ℕ) (c : BallClass) :
    MeasurableSet (FrRead g r c) := by
  have : FrRead g r c = ⋂ N : ℕ, ⋃ s : ℕ, ⋃ (_ : N ≤ s),
      {σ : ℕ → Option MapWM | g r (σ s) = some c} := by
    ext σ
    simp only [FrRead, Set.mem_setOf_eq, Filter.frequently_atTop, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h N; obtain ⟨s, hs, hh⟩ := h N; exact ⟨s, hs, hh⟩
    · intro h N; obtain ⟨s, hs, hh⟩ := h N; exact ⟨s, hs, hh⟩
  rw [this]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have h : MeasurableSet[(⊤ : MeasurableSpace (Option MapWM))]
      {o : Option MapWM | g r o = some c} := MeasurableSpace.measurableSet_top
  have h2 := (measurable_pi_apply (X := fun _ : ℕ => Option MapWM) s) h
  exact h2

theorem limOf_iff (σ : ℕ → Option MapWM) :
    (∃ y, LimOf g σ y) ↔ (∀ r, ∃ c, σ ∈ EvRead g r c ∧ σ ∈ FrRead g r c) ∧
      ∀ r c c', (σ ∈ EvRead g r c ∧ σ ∈ FrRead g r c) →
        (σ ∈ EvRead g (r + 1) c' ∧ σ ∈ FrRead g (r + 1) c') → RestrictRel r c c' := by
  have key : ∀ y : LocalMap, LimOf g σ y → ∀ r c, (σ ∈ EvRead g r c ∧ σ ∈ FrRead g r c) →
      c = y.1 r := by
    intro y hy r c ⟨h1, h2⟩
    obtain ⟨s, a, b⟩ := (h1.and_frequently (hy r).2).exists
    exact (a _ b).symm
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun r => ⟨y.1 r, (hy r).1, (hy r).2⟩, fun r c c' h1 h2 => ?_⟩
    rw [key y hy r c h1, key y hy (r + 1) c' h2]; exact y.2 r
  · rintro ⟨h1, h2⟩
    choose c hc using h1
    exact ⟨⟨c, fun r => h2 r (c r) (c (r + 1)) (hc r) (hc (r + 1))⟩, fun r => hc r⟩

theorem measurableSet_limOf (g : ℕ → Option MapWM → Option BallClass) :
    MeasurableSet {σ : ℕ → Option MapWM | ∃ y, LimOf g σ y} := by
  have : {σ : ℕ → Option MapWM | ∃ y, LimOf g σ y} =
      (⋂ r : ℕ, ⋃ c : BallClass, (EvRead g r c ∩ FrRead g r c)) ∩
        ⋂ r : ℕ, ⋂ c : BallClass, ⋂ c' : BallClass,
          ((EvRead g r c ∩ FrRead g r c)ᶜ ∪ (EvRead g (r + 1) c' ∩ FrRead g (r + 1) c')ᶜ ∪
            {_σ | RestrictRel r c c'}) := by
    ext σ
    rw [Set.mem_setOf_eq, limOf_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff,
      Set.mem_setOf_eq]
    refine and_congr Iff.rfl ?_
    refine forall_congr' fun r => forall_congr' fun c => forall_congr' fun c' => ?_
    tauto
  rw [this]
  refine (MeasurableSet.iInter fun r => MeasurableSet.iUnion fun c =>
    (measurableSet_evRead g r c).inter (measurableSet_frRead g r c)).inter ?_
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
  exact ((((measurableSet_evRead g r c).inter (measurableSet_frRead g r c)).compl).union
    (((measurableSet_evRead g (r + 1) c').inter (measurableSet_frRead g (r + 1) c')).compl)).union
    (MeasurableSet.const _)

theorem measurableSet_limOf_mem (g : ℕ → Option MapWM → Option BallClass) {T : Set LocalMap}
    (hT : MeasurableSet T) : MeasurableSet {σ : ℕ → Option MapWM | ∃ y ∈ T, LimOf g σ y} := by
  have hT' : MeasurableSet[MeasurableSpace.generateFrom (DirectedDistances.Probability.localCylinders
      (fun r (x : LocalMap) => LocalMap.ball r x))] T := by
    rw [← BipolarBusemann.Internal.LocalLimit.Limit.borel_eq_generateFrom_cylinders]; exact hT
  let M' : MeasurableSpace LocalMap :=
    { MeasurableSet' := fun T => MeasurableSet {σ : ℕ → Option MapWM | ∃ y ∈ T, LimOf g σ y}
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro T hT
        have : {σ : ℕ → Option MapWM | ∃ y ∈ Tᶜ, LimOf g σ y} =
            {σ | ∃ y, LimOf g σ y} \ {σ | ∃ y ∈ T, LimOf g σ y} := by
          ext σ
          simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_diff]
          constructor
          · rintro ⟨y, hyT, hy⟩
            exact ⟨⟨y, hy⟩, fun ⟨y', hy'T, hy'⟩ => hyT ((LimOf.unique hy hy') ▸ hy'T)⟩
          · rintro ⟨⟨y, hy⟩, h⟩
            exact ⟨y, fun hyT => h ⟨y, hyT, hy⟩, hy⟩
        show MeasurableSet {σ : ℕ → Option MapWM | ∃ y ∈ Tᶜ, LimOf g σ y}
        rw [this]
        exact (measurableSet_limOf g).diff hT
      measurableSet_iUnion := by
        intro f hf
        have : {σ : ℕ → Option MapWM | ∃ y ∈ ⋃ i, f i, LimOf g σ y} =
            ⋃ i, {σ | ∃ y ∈ f i, LimOf g σ y} := by
          ext σ
          simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨y, ⟨i, hi⟩, hy⟩
            exact ⟨i, y, hi, hy⟩
          · rintro ⟨i, y, hi, hy⟩
            exact ⟨y, ⟨i, hi⟩, hy⟩
        show MeasurableSet {σ : ℕ → Option MapWM | ∃ y ∈ ⋃ i, f i, LimOf g σ y}
        rw [this]
        exact MeasurableSet.iUnion hf }
  have hle : MeasurableSpace.generateFrom (DirectedDistances.Probability.localCylinders
      (fun r (x : LocalMap) => LocalMap.ball r x)) ≤ M' := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r, c, rfl⟩
    show MeasurableSet {σ : ℕ → Option MapWM | ∃ y ∈ (LocalMap.ball r ⁻¹' {c} : Set LocalMap), LimOf g σ y}
    have : {σ : ℕ → Option MapWM | ∃ y ∈ (LocalMap.ball r ⁻¹' {c} : Set LocalMap), LimOf g σ y} =
        {σ | ∃ y, LimOf g σ y} ∩ (EvRead g r c ∩ FrRead g r c) := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        EvRead, FrRead, LocalMap.ball]
      constructor
      · rintro ⟨y, rfl, hy⟩
        exact ⟨⟨y, hy⟩, (hy r).1, (hy r).2⟩
      · rintro ⟨⟨y, hy⟩, h1, h2⟩
        refine ⟨y, ?_, hy⟩
        obtain ⟨s, a, b⟩ := (h1.and_frequently (hy r).2).exists
        exact (a _ b)
    rw [this]
    exact (measurableSet_limOf g).inter ((measurableSet_evRead g r c).inter (measurableSet_frRead g r c))
  exact hle _ hT'

/-- **The limit map is measurable.** -/
theorem measurable_lamLim (g : ℕ → Option MapWM → Option BallClass) :
    Measurable (lamLim g) := by
  intro S hS
  have hT : MeasurableSet (some ⁻¹' S : Set LocalMap) := hS
  have : lamLim g ⁻¹' S =
      ({σ | ∃ y, LimOf g σ y}ᶜ ∩ {_σ | (none : Option LocalMap) ∈ S}) ∪
        {σ | ∃ y ∈ (some ⁻¹' S : Set LocalMap), LimOf g σ y} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq]
    by_cases h : ∃ y, LimOf g σ y
    · obtain ⟨y, hy⟩ := h
      rw [lamLim_eq_some hy]
      constructor
      · intro hS'; exact Or.inr ⟨y, hS', hy⟩
      · rintro (⟨h1, -⟩ | ⟨y', hy'S, hy'⟩)
        · exact absurd ⟨y, hy⟩ h1
        · rw [LimOf.unique hy hy'] ; exact hy'S
    · rw [lamLim_eq_none h]
      constructor
      · intro hS'; exact Or.inl ⟨h, hS'⟩
      · rintro (⟨-, h2⟩ | ⟨y', -, hy'⟩)
        · exact h2
        · exact absurd ⟨y', hy'⟩ h
  rw [this]
  exact (((measurableSet_limOf g).compl).inter (MeasurableSet.const _)).union
    (measurableSet_limOf_mem g hT)

end BipolarBusemann.Internal.Quadrant

end
