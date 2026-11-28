module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusLimMeas
public import BipolarBusemann.Frozen.Infinite.faceSideHalf
public import BipolarBusemann.Frozen.Infinite.leftPathHalf
public import BipolarBusemann.Frozen.Infinite.LeftFacesHalf
public import BipolarBusemann.Frozen.Infinite.RightFacesHalf
public import BipolarBusemann.Frozen.Infinite.FaceAdjHalf
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Quadrant.betaEdgesHalf

/-!
# Measurability of the side-edge sets of `hatMap` and `hatMap'` (packet D2)

Every ingredient of `SideEdgesHalf ζ (betaEdgesHalf ζ) b` is a measurable function of the walk `ζ`:

* `faceSideHalf ζ e b` and `leftPathHalf ζ i v` have measurable level sets (`QbMeasOpt`): they are eventual values
  of stage readings (`qbMeasOpt_evLim`);
* `{ζ | e ∈ betaEdgesHalf ζ}` is a countable union of such level sets;
* reachability in a countable graph whose edge relation is a measurable event is a measurable event
  (`hm_measurableSet_rtg`): it is the countable union over path lengths of finite compositions;
* hence `{ζ | e ∈ LeftFacesHalf ζ (betaEdgesHalf ζ)}`, the right version, and `{ζ | e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) b}`
  are measurable, for every `e` and with no almost-sure input.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Relation
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-! ### Reachability -/

theorem hm_measurableSet_rtg {R : (ℕ → Step) → ℕ → ℕ → Prop}
    (h : ∀ x y, MeasurableSet {ζ | R ζ x y}) (a b : ℕ) :
    MeasurableSet {ζ | ReflTransGen (R ζ) a b} := by
  let S : ℕ → ℕ → Set (ℕ → Step) := fun n => Nat.rec (fun b => {_ζ | a = b})
    (fun _ ih b => ⋃ c : ℕ, ih c ∩ {ζ | R ζ c b}) n
  have hS : ∀ n b, MeasurableSet (S n b) := by
    intro n
    induction n with
    | zero => intro b; exact MeasurableSet.const _
    | succ n ih => intro b; exact MeasurableSet.iUnion fun c => (ih c).inter (h c b)
  have hS0 : ∀ b, S 0 b = {_ζ | a = b} := fun _ => rfl
  have hSs : ∀ n b, S (n + 1) b = ⋃ c : ℕ, S n c ∩ {ζ | R ζ c b} := fun _ _ => rfl
  have : {ζ | ReflTransGen (R ζ) a b} = ⋃ n, S n b := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hr
      induction hr with
      | refl => exact ⟨0, by rw [hS0]; rfl⟩
      | @tail b' c' _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [hSs]
        exact Set.mem_iUnion.2 ⟨b', hn, hbc⟩
    · rintro ⟨n, hn⟩
      induction n generalizing b with
      | zero => rw [hS0] at hn; exact (show a = b from hn) ▸ ReflTransGen.refl
      | succ n ih =>
        rw [hSs] at hn
        obtain ⟨c, hc1, hc2⟩ := Set.mem_iUnion.1 hn
        exact (ih c hc1).tail hc2
  rw [this]
  exact MeasurableSet.iUnion fun n => hS n b

/-! ### Level sets of the frozen ingredients -/

theorem qbMeasOpt_faceSideHalf (e : ℕ) (b : Bool) : QbMeasOpt fun ζ => faceSideHalf ζ e b :=
  qbMeasOpt_evLim fun _ s => faceIdOfDart s (2 * e + if b then 1 else 0)

theorem qbMeasOpt_leftPathHalf (n : ℕ) : ∀ v : ℕ, QbMeasOpt fun ζ => leftPathHalf ζ n v := by
  induction n with
  | zero => intro v; exact qbMeasOpt_leftOutHalf v
  | succ n ih =>
    intro v
    exact (qbMeasOpt_leftOutHalf v).bind fun e => (qbMeasOpt_edgeEnd e true).bind fun w => ih w

theorem hm_endId_zero (ζ : ℕ → Step) (σ : Bool) : endId ζ 0 σ = endId (fun _ => Step.east) 0 σ := rfl

theorem hm_measurableSet_betaEdgesHalf (e : ℕ) : MeasurableSet {ζ | e ∈ betaEdgesHalf ζ} := by
  have : {ζ | e ∈ betaEdgesHalf ζ} =
      ⋃ i : ℕ, {ζ | leftPathHalf ζ i (endId (fun _ => Step.east) 0 false) = some e} := by
    ext ζ
    simp only [betaEdgesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, hm_endId_zero ζ false]
  rw [this]
  exact MeasurableSet.iUnion fun i => qbMeasOpt_leftPathHalf i _ e

theorem hm_measurableSet_faceSide (e : ℕ) (b : Bool) (f : ℕ) :
    MeasurableSet {ζ | faceSideHalf ζ e b = some f} := qbMeasOpt_faceSideHalf e b f

/-! ### Face adjacency and the face closures -/

theorem hm_measurableSet_faceAdj (x y : ℕ) :
    MeasurableSet {ζ | FaceAdjHalf ζ (betaEdgesHalf ζ) x y} := by
  have : {ζ | FaceAdjHalf ζ (betaEdgesHalf ζ) x y} =
      ⋃ e : ℕ, {ζ | e ∈ betaEdgesHalf ζ}ᶜ ∩ ({ζ | faceSideHalf ζ e false = some x} ∩
        {ζ | faceSideHalf ζ e true = some y}) := by
    ext ζ
    simp only [FaceAdjHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hm_measurableSet_betaEdgesHalf e).compl.inter
    ((hm_measurableSet_faceSide e false x).inter (hm_measurableSet_faceSide e true y))

theorem hm_measurableSet_faceReach (a b : ℕ) :
    MeasurableSet {ζ | ReflTransGen
      (fun x y => FaceAdjHalf ζ (betaEdgesHalf ζ) x y ∨ FaceAdjHalf ζ (betaEdgesHalf ζ) y x) a b} :=
  hm_measurableSet_rtg (R := fun ζ x y =>
      FaceAdjHalf ζ (betaEdgesHalf ζ) x y ∨ FaceAdjHalf ζ (betaEdgesHalf ζ) y x)
    (fun x y => (hm_measurableSet_faceAdj x y).union (hm_measurableSet_faceAdj y x)) a b

theorem hm_measurableSet_leftFaces (f : ℕ) :
    MeasurableSet {ζ | f ∈ LeftFacesHalf ζ (betaEdgesHalf ζ)} := by
  have : {ζ | f ∈ LeftFacesHalf ζ (betaEdgesHalf ζ)} =
      ⋃ e : ℕ, {ζ | e ∈ betaEdgesHalf ζ} ∩ ⋃ f₀ : ℕ, ({ζ | faceSideHalf ζ e false = some f₀} ∩
        {ζ | ReflTransGen
          (fun x y => FaceAdjHalf ζ (betaEdgesHalf ζ) x y ∨ FaceAdjHalf ζ (betaEdgesHalf ζ) y x) f₀ f}) := by
    ext ζ
    simp only [LeftFacesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hm_measurableSet_betaEdgesHalf e).inter
    (MeasurableSet.iUnion fun f₀ => (hm_measurableSet_faceSide e false f₀).inter
      (hm_measurableSet_faceReach f₀ f))

theorem hm_measurableSet_rightFaces (f : ℕ) :
    MeasurableSet {ζ | f ∈ RightFacesHalf ζ (betaEdgesHalf ζ)} := by
  have : {ζ | f ∈ RightFacesHalf ζ (betaEdgesHalf ζ)} =
      ⋃ e : ℕ, {ζ | e ∈ betaEdgesHalf ζ} ∩ ⋃ f₀ : ℕ, ({ζ | faceSideHalf ζ e true = some f₀} ∩
        {ζ | ReflTransGen
          (fun x y => FaceAdjHalf ζ (betaEdgesHalf ζ) x y ∨ FaceAdjHalf ζ (betaEdgesHalf ζ) y x) f₀ f}) := by
    ext ζ
    simp only [RightFacesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hm_measurableSet_betaEdgesHalf e).inter
    (MeasurableSet.iUnion fun f₀ => (hm_measurableSet_faceSide e true f₀).inter
      (hm_measurableSet_faceReach f₀ f))

/-- **The side-edge sets of `hatMap` (`left = false`) and `hatMap'` (`left = true`) have measurable traces.** -/
theorem hm_measurableSet_sideEdges (b : Bool) (e : ℕ) :
    MeasurableSet {ζ | e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) b} := by
  have : {ζ | e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) b} =
      {ζ | e ∈ betaEdgesHalf ζ} ∪ ⋃ f : ℕ,
        ({ζ | f ∈ (if b then LeftFacesHalf ζ (betaEdgesHalf ζ) else RightFacesHalf ζ (betaEdgesHalf ζ))} ∩
          ({ζ | faceSideHalf ζ e false = some f} ∪ {ζ | faceSideHalf ζ e true = some f})) := by
    ext ζ
    simp only [SideEdgesHalf, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      exists_prop]
  rw [this]
  refine (hm_measurableSet_betaEdgesHalf e).union (MeasurableSet.iUnion fun f => ?_)
  refine MeasurableSet.inter ?_ ((hm_measurableSet_faceSide e false f).union (hm_measurableSet_faceSide e true f))
  cases b
  · simpa using hm_measurableSet_rightFaces f
  · simpa using hm_measurableSet_leftFaces f

end BipolarBusemann.Internal.Section4

end
