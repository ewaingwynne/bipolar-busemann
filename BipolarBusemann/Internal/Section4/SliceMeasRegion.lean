module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatMeasFace
public import BipolarBusemann.Frozen.Infinite.LeftFacesHalf
public import BipolarBusemann.Frozen.Infinite.RightFacesHalf
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.Infinite.BetweenEdgesHalf
public import BipolarBusemann.Frozen.Infinite.BetweenFacesHalf
public import BipolarBusemann.Frozen.Infinite.FaceAdjHalf

/-!
# C3b-factor: measurability of the face regions of a path of variable shape

`HatMeasFace` proves that the side-edge sets of the fixed edge set `betaEdgesHalf ζ` have measurable
traces.  Here the edge set `P ω` of the path is an arbitrary measurably varying set (e.g. `Set.range (p ω)`
for a path `p` that is itself a coordinate), and the walk is `w ω`:

* `measurableSet_leftFacesHalf_gen`, `measurableSet_rightFacesHalf_gen`,
  `measurableSet_sideEdgesHalf_gen`, `measurableSet_betweenFacesHalf_gen`, `measurableSet_betweenEdgesHalf_gen`:
  the traces `{ω | f ∈ …}` are measurable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Relation

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_rtg_gen {R : Ω → ℕ → ℕ → Prop} (h : ∀ x y, MeasurableSet {ω | R ω x y})
    (a b : ℕ) : MeasurableSet {ω | ReflTransGen (R ω) a b} := by
  let S : ℕ → ℕ → Set Ω := fun n => Nat.rec (fun b => {_ω | a = b})
    (fun _ ih b => ⋃ c : ℕ, ih c ∩ {ω | R ω c b}) n
  have hS : ∀ n b, MeasurableSet (S n b) := by
    intro n
    induction n with
    | zero => intro b; exact MeasurableSet.const _
    | succ n ih => intro b; exact MeasurableSet.iUnion fun c => (ih c).inter (h c b)
  have hS0 : ∀ b, S 0 b = {_ω | a = b} := fun _ => rfl
  have hSs : ∀ n b, S (n + 1) b = ⋃ c : ℕ, S n c ∩ {ω | R ω c b} := fun _ _ => rfl
  have : {ω | ReflTransGen (R ω) a b} = ⋃ n, S n b := by
    ext ω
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

variable {w : Ω → ℕ → Step} {P B : Ω → Set ℕ}

theorem measurableSet_faceSide_gen (hw : Measurable w) (e : ℕ) (b : Bool) (f : ℕ) :
    MeasurableSet {ω | faceSideHalf (w ω) e b = some f} :=
  hw (hm_measurableSet_faceSide e b f)

theorem measurableSet_faceAdj_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (x y : ℕ) : MeasurableSet {ω | FaceAdjHalf (w ω) (P ω) x y} := by
  have : {ω | FaceAdjHalf (w ω) (P ω) x y} =
      ⋃ e : ℕ, {ω | e ∈ P ω}ᶜ ∩ ({ω | faceSideHalf (w ω) e false = some x} ∩
        {ω | faceSideHalf (w ω) e true = some y}) := by
    ext ω
    simp only [FaceAdjHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hP e).compl.inter
    ((measurableSet_faceSide_gen hw e false x).inter (measurableSet_faceSide_gen hw e true y))

theorem measurableSet_faceReach_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (a b : ℕ) :
    MeasurableSet {ω | ReflTransGen
      (fun x y => FaceAdjHalf (w ω) (P ω) x y ∨ FaceAdjHalf (w ω) (P ω) y x) a b} :=
  measurableSet_rtg_gen (R := fun ω x y => FaceAdjHalf (w ω) (P ω) x y ∨ FaceAdjHalf (w ω) (P ω) y x)
    (fun x y => (measurableSet_faceAdj_gen hw hP x y).union (measurableSet_faceAdj_gen hw hP y x)) a b

theorem measurableSet_leftFacesHalf_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (f : ℕ) : MeasurableSet {ω | f ∈ LeftFacesHalf (w ω) (P ω)} := by
  have : {ω | f ∈ LeftFacesHalf (w ω) (P ω)} =
      ⋃ e : ℕ, {ω | e ∈ P ω} ∩ ⋃ f₀ : ℕ, ({ω | faceSideHalf (w ω) e false = some f₀} ∩
        {ω | ReflTransGen
          (fun x y => FaceAdjHalf (w ω) (P ω) x y ∨ FaceAdjHalf (w ω) (P ω) y x) f₀ f}) := by
    ext ω
    simp only [LeftFacesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hP e).inter
    (MeasurableSet.iUnion fun f₀ => (measurableSet_faceSide_gen hw e false f₀).inter
      (measurableSet_faceReach_gen hw hP f₀ f))

theorem measurableSet_rightFacesHalf_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (f : ℕ) : MeasurableSet {ω | f ∈ RightFacesHalf (w ω) (P ω)} := by
  have : {ω | f ∈ RightFacesHalf (w ω) (P ω)} =
      ⋃ e : ℕ, {ω | e ∈ P ω} ∩ ⋃ f₀ : ℕ, ({ω | faceSideHalf (w ω) e true = some f₀} ∩
        {ω | ReflTransGen
          (fun x y => FaceAdjHalf (w ω) (P ω) x y ∨ FaceAdjHalf (w ω) (P ω) y x) f₀ f}) := by
    ext ω
    simp only [RightFacesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [this]
  exact MeasurableSet.iUnion fun e => (hP e).inter
    (MeasurableSet.iUnion fun f₀ => (measurableSet_faceSide_gen hw e true f₀).inter
      (measurableSet_faceReach_gen hw hP f₀ f))

/-- The faces bordering an edge `e` that belong to a measurably varying set of faces give a measurable
set of edges. -/
theorem measurableSet_bordering_gen (hw : Measurable w) {F : Ω → Set ℕ}
    (hF : ∀ f, MeasurableSet {ω | f ∈ F ω}) (e : ℕ) :
    MeasurableSet {ω | ∃ f ∈ F ω,
      faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} := by
  have : {ω | ∃ f ∈ F ω, faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} =
      ⋃ f : ℕ, {ω | f ∈ F ω} ∩ ({ω | faceSideHalf (w ω) e false = some f} ∪
        {ω | faceSideHalf (w ω) e true = some f}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union]
  rw [this]
  exact MeasurableSet.iUnion fun f => (hF f).inter
    ((measurableSet_faceSide_gen hw e false f).union (measurableSet_faceSide_gen hw e true f))

theorem measurableSet_sideEdgesHalf_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (b : Bool) (e : ℕ) : MeasurableSet {ω | e ∈ SideEdgesHalf (w ω) (P ω) b} := by
  have : {ω | e ∈ SideEdgesHalf (w ω) (P ω) b} =
      {ω | e ∈ P ω} ∪ {ω | ∃ f ∈ (if b then LeftFacesHalf (w ω) (P ω) else RightFacesHalf (w ω) (P ω)),
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} := by
    ext ω
    simp only [SideEdgesHalf, Set.mem_ofPred_eq, Set.mem_union]
  rw [this]
  refine (hP e).union (measurableSet_bordering_gen hw (F := fun ω =>
    if b then LeftFacesHalf (w ω) (P ω) else RightFacesHalf (w ω) (P ω)) (fun f => ?_) e)
  cases b
  · simpa using measurableSet_rightFacesHalf_gen hw hP f
  · simpa using measurableSet_leftFacesHalf_gen hw hP f

theorem measurableSet_betweenFacesHalf_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (hB : ∀ e, MeasurableSet {ω | e ∈ B ω}) (left : Bool) (f : ℕ) :
    MeasurableSet {ω | f ∈ BetweenFacesHalf (w ω) (P ω) (B ω) left} := by
  have hPB : ∀ e, MeasurableSet {ω | e ∈ P ω ∪ B ω} := fun e => (hP e).union (hB e)
  have : {ω | f ∈ BetweenFacesHalf (w ω) (P ω) (B ω) left} =
      ⋃ e : ℕ, {ω | e ∈ P ω} ∩ {ω | e ∈ B ω}ᶜ ∩ ⋃ f₀ : ℕ, ({ω | faceSideHalf (w ω) e (!left) = some f₀} ∩
        {ω | ReflTransGen (fun x y => FaceAdjHalf (w ω) (P ω ∪ B ω) x y ∨
          FaceAdjHalf (w ω) (P ω ∪ B ω) y x) f₀ f}) := by
    ext ω
    simp only [BetweenFacesHalf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, exists_prop, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun e => ((hP e).inter (hB e).compl).inter
    (MeasurableSet.iUnion fun f₀ => (measurableSet_faceSide_gen hw e (!left) f₀).inter
      (measurableSet_faceReach_gen (P := fun ω => P ω ∪ B ω) hw hPB f₀ f))

theorem measurableSet_betweenEdgesHalf_gen (hw : Measurable w) (hP : ∀ e, MeasurableSet {ω | e ∈ P ω})
    (hB : ∀ e, MeasurableSet {ω | e ∈ B ω}) (left : Bool) (e : ℕ) :
    MeasurableSet {ω | e ∈ BetweenEdgesHalf (w ω) (P ω) (B ω) left} := by
  have : {ω | e ∈ BetweenEdgesHalf (w ω) (P ω) (B ω) left} =
      {ω | e ∈ P ω} ∪ {ω | e ∈ B ω} ∪ {ω | ∃ f ∈ BetweenFacesHalf (w ω) (P ω) (B ω) left,
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} := by
    ext ω
    simp only [BetweenEdgesHalf, Set.mem_ofPred_eq, Set.mem_union, or_assoc]
  rw [this]
  exact ((hP e).union (hB e)).union (measurableSet_bordering_gen hw
    (F := fun ω => BetweenFacesHalf (w ω) (P ω) (B ω) left)
    (measurableSet_betweenFacesHalf_gen hw hP hB left) e)

/-- The set of edges of a path `p ω : ℕ → ℕ` has measurable level sets when `p` is measurable. -/
theorem measurableSet_range_gen {p : Ω → ℕ → ℕ} (hp : Measurable p) (e : ℕ) :
    MeasurableSet {ω | e ∈ Set.range (p ω)} := by
  have : {ω | e ∈ Set.range (p ω)} = ⋃ i : ℕ, {ω | p ω i = e} := by
    ext ω; simp [Set.mem_range]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i |>.comp hp) (measurableSet_singleton e)

end BipolarBusemann.Internal.Section4
