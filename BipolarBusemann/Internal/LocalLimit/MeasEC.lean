module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitCompat
public import BipolarBusemann.Frozen.Local.localOfRel
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
public import BipolarBusemann.Frozen.Local.instCountableBallClass
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceBallClass

/-!
# The eventually-constant (EC) measurability lemma (packet LL-D1)

* `measurableSet_eventually`: `{ω | ∀ᶠ k, ω ∈ S k}` is measurable if every `S k` is;
* `measurableSet_ecLim_eq`, `measurable_ecLim`: the eventually-constant limit `ecLim f` of measurable maps
  into a countable discrete type, with value `none` where `f k ω` is not eventually constant;
* `measurable_localOfRel_eventually`: for a family of measurable sets `P k r c` of "the radius-`r` ball at
  time `k` is `c`", functional in `c`, the map `ω ↦ localOfRel fun r c => ∀ᶠ k, ω ∈ P k r c` into
  `Option LocalMap` is measurable.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace BipolarBusemann

namespace Meas

section Basic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `{ω | ∀ᶠ k, ω ∈ S k}` is `⋃_N ⋂_{k ≥ N} S k`. -/
theorem measurableSet_eventually {S : ℕ → Set Ω} (h : ∀ k, MeasurableSet (S k)) :
    MeasurableSet {ω | ∀ᶠ k in atTop, ω ∈ S k} := by
  have : {ω | ∀ᶠ k in atTop, ω ∈ S k} = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), S k := by
    ext ω
    simp only [Set.mem_setOf_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
  rw [this]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => h k

/-- `{ω | ∃ᶠ k, ω ∈ S k}` is `⋂_N ⋃_{k ≥ N} S k`. -/
theorem measurableSet_frequently {S : ℕ → Set Ω} (h : ∀ k, MeasurableSet (S k)) :
    MeasurableSet {ω | ∃ᶠ k in atTop, ω ∈ S k} := by
  have : {ω | ∃ᶠ k in atTop, ω ∈ S k} = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), S k := by
    ext ω
    simp only [Set.mem_setOf_eq, frequently_atTop, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => h k

end Basic

section EcLim

variable {Ω β : Type*}

/-- The eventually-constant limit of `f k ω`; `none` if it is not eventually constant. -/
def ecLim (f : ℕ → Ω → β) (ω : Ω) : Option β := by
  classical
  exact if h : ∃ b, ∀ᶠ k in atTop, f k ω = b then some h.choose else none

theorem ecLim_eq_some {f : ℕ → Ω → β} {ω : Ω} {b : β} (h : ∀ᶠ k in atTop, f k ω = b) :
    ecLim f ω = some b := by
  classical
  have hex : ∃ b, ∀ᶠ k in atTop, f k ω = b := ⟨b, h⟩
  unfold ecLim
  rw [dif_pos hex]
  congr 1
  obtain ⟨k, h1, h2⟩ := (hex.choose_spec.and h).exists
  exact h1.symm.trans h2

theorem ecLim_eq_none {f : ℕ → Ω → β} {ω : Ω} (h : ¬ ∃ b, ∀ᶠ k in atTop, f k ω = b) :
    ecLim f ω = none := by
  unfold ecLim
  rw [dif_neg h]

theorem ecLim_eq_some_iff {f : ℕ → Ω → β} {ω : Ω} {b : β} :
    ecLim f ω = some b ↔ ∀ᶠ k in atTop, f k ω = b := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ b, ∀ᶠ k in atTop, f k ω = b
    · unfold ecLim at h
      rw [dif_pos hex] at h
      rw [← Option.some.inj h]; exact hex.choose_spec
    · rw [ecLim_eq_none hex] at h; exact absurd h (by simp)
  · exact ecLim_eq_some

variable [MeasurableSpace Ω]

/-- **EC lemma, level sets.** `{ecLim f = some b} = ⋃_N ⋂_{k ≥ N} {f k = b}` is measurable. -/
theorem measurableSet_ecLim_eq {f : ℕ → Ω → β} (hf : ∀ k b, MeasurableSet {ω | f k ω = b}) (b : β) :
    MeasurableSet {ω | ecLim f ω = some b} := by
  simp only [ecLim_eq_some_iff]
  exact measurableSet_eventually fun k => hf k b

/-- `{ecLim f = none}` is measurable (countable `β`). -/
theorem measurableSet_ecLim_none [Countable β] {f : ℕ → Ω → β}
    (hf : ∀ k b, MeasurableSet {ω | f k ω = b}) : MeasurableSet {ω | ecLim f ω = none} := by
  have : {ω | ecLim f ω = none} = (⋃ b : β, {ω | ecLim f ω = some b})ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h b hb; rw [h] at hb; exact absurd hb (by simp)
    · intro h
      by_contra hn
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hn
      exact h b hb
  rw [this]
  exact (MeasurableSet.iUnion fun b => measurableSet_ecLim_eq hf b).compl

open Classical in
/-- **EC lemma.** The eventually-constant limit of measurable maps into a countable type, with `none`
elsewhere, is measurable for the discrete σ-algebra on `Option β`. -/
theorem measurable_ecLim [Countable β] {f : ℕ → Ω → β}
    (hf : ∀ k b, MeasurableSet {ω | f k ω = b}) :
    Measurable[_, (⊤ : MeasurableSpace (Option β))] (ecLim f) := by
  intro S _
  have : ecLim f ⁻¹' S = (⋃ b ∈ {b : β | some b ∈ S}, {ω | ecLim f ω = some b}) ∪
      (if none ∈ S then {ω | ecLim f ω = none} else ∅) := by
    ext ω
    cases h : ecLim f ω with
    | none => by_cases hn : none ∈ S <;> simp [h, hn]
    | some b => simp [h]
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => measurableSet_ecLim_eq hf b
  · split_ifs
    · exact measurableSet_ecLim_none hf
    · exact MeasurableSet.empty

end EcLim

section LocalMapVersion

open BipolarBusemann

variable {Ω : Type*} [MeasurableSpace Ω]

/-- "The ball readings are eventually the radius-`r` ball of `x`". -/
def EvBall (P : ℕ → ℕ → BallClass → Set Ω) (r : ℕ) (c : BallClass) : Set Ω :=
  {ω | ∀ᶠ k in atTop, ω ∈ P k r c}

/-- `x` is the limit point of the eventual ball readings at `ω`. -/
def EvLim (P : ℕ → ℕ → BallClass → Set Ω) (ω : Ω) (x : LocalMap) : Prop :=
  ∀ r, ω ∈ EvBall P r (x.1 r)

/-- The functional-readings hypothesis: at each time at most one class is read per radius. -/
def PFunctional (P : ℕ → ℕ → BallClass → Set Ω) : Prop :=
  ∀ k r c c' ω, ω ∈ P k r c → ω ∈ P k r c' → c = c'

variable {P : ℕ → ℕ → BallClass → Set Ω}

theorem EvBall.unique (hP : PFunctional P) {ω : Ω} {r : ℕ} {c c' : BallClass}
    (h : ω ∈ EvBall P r c) (h' : ω ∈ EvBall P r c') : c = c' := by
  obtain ⟨k, a, b⟩ := (h.and h').exists
  exact hP k r c c' ω a b

theorem EvLim.unique (hP : PFunctional P) {ω : Ω} {x y : LocalMap} (hx : EvLim P ω x)
    (hy : EvLim P ω y) : x = y := by
  apply Subtype.ext
  funext r
  exact EvBall.unique hP (hx r) (hy r)

/-- The map of the EC lemma into `Option LocalMap`. -/
def ballLim (P : ℕ → ℕ → BallClass → Set Ω) (ω : Ω) : Option LocalMap :=
  localOfRel fun r c => ω ∈ EvBall P r c

theorem ballLim_eq_some (hP : PFunctional P) {ω : Ω} {x : LocalMap} (h : EvLim P ω x) :
    ballLim P ω = some x := by
  classical
  have hex : ∃! y : LocalMap, ∀ r, ω ∈ EvBall P r (y.1 r) := ⟨x, h, fun y hy => EvLim.unique hP hy h⟩
  unfold ballLim localOfRel
  simp only [hex, ↓reduceDIte]
  congr 1
  exact EvLim.unique hP hex.choose_spec.1 h

theorem ballLim_eq_none (hP : PFunctional P) {ω : Ω} (h : ¬ ∃ x, EvLim P ω x) :
    ballLim P ω = none := by
  classical
  unfold ballLim localOfRel
  rw [dif_neg]
  rintro ⟨y, hy, -⟩
  exact h ⟨y, hy⟩

theorem ballLim_eq_some_iff (hP : PFunctional P) {ω : Ω} {x : LocalMap} :
    ballLim P ω = some x ↔ EvLim P ω x := by
  constructor
  · intro h
    by_cases hex : ∃ y, EvLim P ω y
    · obtain ⟨y, hy⟩ := hex
      rw [ballLim_eq_some hP hy] at h
      rw [← Option.some.inj h]; exact hy
    · rw [ballLim_eq_none hP hex] at h; exact absurd h (by simp)
  · exact ballLim_eq_some hP

theorem evLim_iff (hP : PFunctional P) (ω : Ω) :
    (∃ x, EvLim P ω x) ↔ (∀ r, ∃ c, ω ∈ EvBall P r c) ∧
      ∀ r c c', ω ∈ EvBall P r c → ω ∈ EvBall P (r + 1) c' → RestrictRel r c c' := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun r => ⟨x.1 r, hx r⟩, fun r c c' h1 h2 => ?_⟩
    rw [EvBall.unique hP h1 (hx r), EvBall.unique hP h2 (hx (r + 1))]; exact x.2 r
  · rintro ⟨h1, h2⟩
    choose c hc using h1
    exact ⟨⟨c, fun r => h2 r (c r) (c (r + 1)) (hc r) (hc (r + 1))⟩, fun r => hc r⟩

variable (hPm : ∀ k r c, MeasurableSet (P k r c))
include hPm

theorem measurableSet_evBall (r : ℕ) (c : BallClass) : MeasurableSet (EvBall P r c) :=
  measurableSet_eventually fun k => hPm k r c

theorem measurableSet_evLim_ex (hP : PFunctional P) : MeasurableSet {ω | ∃ x, EvLim P ω x} := by
  have : {ω | ∃ x, EvLim P ω x} =
      (⋂ r : ℕ, ⋃ c : BallClass, EvBall P r c) ∩
        ⋂ r : ℕ, ⋂ c : BallClass, ⋂ c' : BallClass,
          ((EvBall P r c)ᶜ ∪ (EvBall P (r + 1) c')ᶜ ∪ {_ω | RestrictRel r c c'}) := by
    ext ω
    rw [Set.mem_setOf_eq, evLim_iff hP]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff,
      Set.mem_setOf_eq]
    refine and_congr Iff.rfl ?_
    refine forall_congr' fun r => forall_congr' fun c => forall_congr' fun c' => ?_
    tauto
  rw [this]
  refine (MeasurableSet.iInter fun r => MeasurableSet.iUnion fun c => measurableSet_evBall hPm r c).inter ?_
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
  exact (((measurableSet_evBall hPm r c).compl).union
    ((measurableSet_evBall hPm (r + 1) c').compl)).union (MeasurableSet.const _)

theorem measurableSet_evLim_mem (hP : PFunctional P) {T : Set LocalMap} (hT : MeasurableSet T) :
    MeasurableSet {ω : Ω | ∃ y ∈ T, EvLim P ω y} := by
  have hT' : MeasurableSet[MeasurableSpace.generateFrom (DirectedDistances.Probability.localCylinders
      (fun r (x : LocalMap) => LocalMap.ball r x))] T := by
    rw [← BipolarBusemann.Internal.LocalLimit.Limit.borel_eq_generateFrom_cylinders]; exact hT
  let M' : MeasurableSpace LocalMap :=
    { MeasurableSet' := fun T => MeasurableSet {ω : Ω | ∃ y ∈ T, EvLim P ω y}
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro T hT
        have : {ω : Ω | ∃ y ∈ Tᶜ, EvLim P ω y} =
            {ω | ∃ y, EvLim P ω y} \ {ω | ∃ y ∈ T, EvLim P ω y} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_diff]
          constructor
          · rintro ⟨y, hyT, hy⟩
            exact ⟨⟨y, hy⟩, fun ⟨y', hy'T, hy'⟩ => hyT ((EvLim.unique hP hy hy') ▸ hy'T)⟩
          · rintro ⟨⟨y, hy⟩, h⟩
            exact ⟨y, fun hyT => h ⟨y, hyT, hy⟩, hy⟩
        show MeasurableSet {ω : Ω | ∃ y ∈ Tᶜ, EvLim P ω y}
        rw [this]
        exact (measurableSet_evLim_ex hPm hP).diff hT
      measurableSet_iUnion := by
        intro f hf
        have : {ω : Ω | ∃ y ∈ ⋃ i, f i, EvLim P ω y} = ⋃ i, {ω | ∃ y ∈ f i, EvLim P ω y} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨y, ⟨i, hi⟩, hy⟩
            exact ⟨i, y, hi, hy⟩
          · rintro ⟨i, y, hi, hy⟩
            exact ⟨y, ⟨i, hi⟩, hy⟩
        show MeasurableSet {ω : Ω | ∃ y ∈ ⋃ i, f i, EvLim P ω y}
        rw [this]
        exact MeasurableSet.iUnion hf }
  have hle : MeasurableSpace.generateFrom (DirectedDistances.Probability.localCylinders
      (fun r (x : LocalMap) => LocalMap.ball r x)) ≤ M' := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r, c, rfl⟩
    show MeasurableSet {ω : Ω | ∃ y ∈ (LocalMap.ball r ⁻¹' {c} : Set LocalMap), EvLim P ω y}
    have : {ω : Ω | ∃ y ∈ (LocalMap.ball r ⁻¹' {c} : Set LocalMap), EvLim P ω y} =
        {ω | ∃ y, EvLim P ω y} ∩ EvBall P r c := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        LocalMap.ball]
      constructor
      · rintro ⟨y, rfl, hy⟩
        exact ⟨⟨y, hy⟩, hy r⟩
      · rintro ⟨⟨y, hy⟩, h1⟩
        exact ⟨y, EvBall.unique hP (hy r) h1, hy⟩
    rw [this]
    exact (measurableSet_evLim_ex hPm hP).inter (measurableSet_evBall hPm r c)
  exact hle _ hT'

/-- **EC lemma, `LocalMap` version.**  If the balls `P k r c` are measurable and functional, the eventual
ball sequence defines a measurable map into `Option LocalMap`. -/
theorem measurable_ballLim (hP : PFunctional P) : Measurable (ballLim P) := by
  intro S hS
  have hT : MeasurableSet (some ⁻¹' S : Set LocalMap) := hS
  have : ballLim P ⁻¹' S =
      ({ω | ∃ y, EvLim P ω y}ᶜ ∩ {_ω | (none : Option LocalMap) ∈ S}) ∪
        {ω | ∃ y ∈ (some ⁻¹' S : Set LocalMap), EvLim P ω y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq]
    by_cases h : ∃ y, EvLim P ω y
    · obtain ⟨y, hy⟩ := h
      rw [ballLim_eq_some hP hy]
      constructor
      · intro hS'; exact Or.inr ⟨y, hS', hy⟩
      · rintro (⟨h1, -⟩ | ⟨y', hy'S, hy'⟩)
        · exact absurd ⟨y, hy⟩ h1
        · rw [EvLim.unique hP hy hy']; exact hy'S
    · rw [ballLim_eq_none hP h]
      constructor
      · intro hS'; exact Or.inl ⟨h, hS'⟩
      · rintro (⟨-, h2⟩ | ⟨y', -, hy'⟩)
        · exact h2
        · exact absurd ⟨y', hy'⟩ h
  rw [this]
  exact (((measurableSet_evLim_ex hPm hP).compl).inter (MeasurableSet.const _)).union
    (measurableSet_evLim_mem hPm hP hT)

end LocalMapVersion

end Meas

end BipolarBusemann

end
