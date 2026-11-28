module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasFut
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# GEOm, part 4: the past ball `ballPastSub` and its measurability (§3.4.1)

`ballPastSub η D X ρ` is the class whose radius-`r` ball is the ball of the restriction of the *past stage*
`m_{a,0} = stage η a (-a).toNat` to the edge sets `D m_{a,0}`, `X m_{a,0}` and the root dart `2 * ρ m_{a,0}`,
for `a` sufficiently negative.  The stage `m_{a,0}` reads `η (a+1), …, η 0` only, and the stage-level data
`D, X, ρ` depend only on the stage, so `ballPastSub` depends only on `η|(-∞,0]`:
`measurable_G1pre` says that `ω ↦ ballPastSub (pastExt ω) D X ρ` is a measurable map
`(Set.Iic 0 → Step) → Option LocalMap` (EC lemma, `Meas.measurable_ballLim`), for every choice of the stage-level
data, and `ballPastSub_pastExt` that it agrees with `ballPastSub η D X ρ` for `η` with that past.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter Internal.Section4 Internal.LocalLimit.Ball

/-- The past ball of the stage-level data `(D, X, ρ)`: the radius-`r` ball of the restriction of the past stage
`m_{a,0}` (`a → -∞`). -/
def ballPastSub (η : ℤ → Step) (D X : KState → Set ℕ) (ρ : KState → ℕ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ a in atBot,
    IsBallAtSub r (stage η a (-a).toNat) (D (stage η a (-a).toNat)) (X (stage η a (-a).toNat))
      (2 * ρ (stage η a (-a).toNat)) c

/-- Extension of a past `ω : (-∞, 0] → Step` by `east` on `[1, ∞)`. -/
def pastExt (ω : Set.Iic (0 : ℤ) → Step) : ℤ → Step := fun j => if h : j ≤ 0 then ω ⟨j, h⟩ else Step.east

theorem measurable_pastExt : Measurable pastExt := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ 0
  · simp only [pastExt, h, dite_true]
    exact measurable_pi_apply _
  · simp only [pastExt, h, dite_false]
    exact measurable_const

theorem pastExt_restrict (η : ℤ → Step) {j : ℤ} (h : j ≤ 0) :
    pastExt (fun i : Set.Iic (0 : ℤ) => η i) j = η j := by
  simp [pastExt, h]

/-- The stage `m_{a,0}` reads the coordinates `≤ 0` only. -/
theorem stage_pastExt {η : ℤ → Step} {a : ℤ} (ha : a ≤ 0) :
    stage (pastExt (fun i : Set.Iic (0 : ℤ) => η i)) a (-a).toNat = stage η a (-a).toNat := by
  unfold stage
  refine Meas.stageN_congr fun i hi => ?_
  simp only [shiftSeq]
  exact pastExt_restrict η (by omega)

theorem ballPastSub_pastExt (η : ℤ → Step) (D X : KState → Set ℕ) (ρ : KState → ℕ) :
    ballPastSub (pastExt (fun i : Set.Iic (0 : ℤ) => η i)) D X ρ = ballPastSub η D X ρ := by
  unfold ballPastSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  constructor
  · intro h
    filter_upwards [h, eventually_le_atBot (0 : ℤ)] with a ha ha0
    rwa [stage_pastExt ha0] at ha
  · intro h
    filter_upwards [h, eventually_le_atBot (0 : ℤ)] with a ha ha0
    rwa [stage_pastExt ha0]

/-- The readings at `a = -k`. -/
def pastReading (D X : KState → Set ℕ) (ρ : KState → ℕ) (k r : ℕ) (c : BallClass) :
    Set (Set.Iic (0 : ℤ) → Step) :=
  {ω | IsBallAtSub r (stage (pastExt ω) (-(k : ℤ)) k) (D (stage (pastExt ω) (-(k : ℤ)) k))
    (X (stage (pastExt ω) (-(k : ℤ)) k)) (2 * ρ (stage (pastExt ω) (-(k : ℤ)) k)) c}

theorem measurableSet_pastReading (D X : KState → Set ℕ) (ρ : KState → ℕ) (k r : ℕ) (c : BallClass) :
    MeasurableSet (pastReading D X ρ k r c) := by
  have h1 := Meas.measurableSet_stage_dep
    (fun s _ => IsBallAtSub r s (D s) (X s) (2 * ρ s) c) (fun s => MeasurableSet.const _) k
  have h2 : Measurable fun ω : Set.Iic (0 : ℤ) → Step => shiftSeq (pastExt ω) (-(k : ℤ)) :=
    (measurable_shiftSeq (-(k : ℤ))).comp measurable_pastExt
  exact h2 h1

theorem pastReading_functional (D X : KState → Set ℕ) (ρ : KState → ℕ) :
    Meas.PFunctional (pastReading D X ρ) := fun _ _ _ _ _ h h' => Meas.isBallAtSub_unique h h'

/-- The measurable version of the past ball. -/
def G1pre (D X : KState → Set ℕ) (ρ : KState → ℕ) (ω : Set.Iic (0 : ℤ) → Step) : Option LocalMap :=
  Meas.ballLim (pastReading D X ρ) ω

theorem measurable_G1pre (D X : KState → Set ℕ) (ρ : KState → ℕ) : Measurable (G1pre D X ρ) :=
  Meas.measurable_ballLim (measurableSet_pastReading D X ρ) (pastReading_functional D X ρ)

theorem eventually_atBot_iff_nat {p : ℤ → Prop} :
    (∀ᶠ a in atBot, p a) ↔ ∀ᶠ k : ℕ in atTop, p (-(k : ℤ)) := by
  constructor
  · intro h
    exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually h
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine eventually_atBot.2 ⟨-(N : ℤ), fun a ha => ?_⟩
    have := hN (-a).toNat (by omega)
    have e : -(((-a).toNat : ℕ) : ℤ) = a := by omega
    rwa [e] at this

theorem G1pre_eq (D X : KState → Set ℕ) (ρ : KState → ℕ) (η : ℤ → Step) :
    G1pre D X ρ (fun i : Set.Iic (0 : ℤ) => η i) = ballPastSub η D X ρ := by
  rw [← ballPastSub_pastExt]
  unfold G1pre Meas.ballLim ballPastSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  simp only [Meas.EvBall, Set.mem_ofPred_eq, pastReading]
  rw [eventually_atBot_iff_nat]
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  have : (-(-(k : ℤ))).toNat = k := by omega
  simp only [this]

end BipolarBusemann

end
