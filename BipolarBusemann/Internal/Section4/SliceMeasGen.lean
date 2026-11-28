module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.MeasBall
public import BipolarBusemann.Frozen.Quadrant.sliceMap
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMapWM
public import BipolarBusemann.Frozen.Maps.instCountableMapWM

/-!
# C3b-factor: measurability of the stage readings on a general parameter space

The packet LL-D1 lemmas (`Meas.measurable_ballOfSub`) are stated on the walk space `ℕ → Step`.  Here the
same statements are proved for `ω ↦ ballOfSub (w ω) (D ω) (Xm ω) (ρ ω)` and for the `sliceMap`
construction, on an arbitrary measurable space `Ω` with a measurable walk `w : Ω → ℕ → Step`, measurable
edge-set traces `D`, `Xm` and a measurable root `ρ : Ω → ℕ` (for instance `Ω = (ℕ → Step) × (ℕ → ℕ)` with a
path as extra coordinate).

* `measurable_ballOfSub_gen`;
* `ksubDM_congr`, `measurable_ofRel_ksubDM`: the class `MapWM.ofRel fun _ M => ∀ᶠ k, Nonempty (KSubDM …)`
  is a measurable function of `(w, D, ρ)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Meas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `Φ s` is measurable for every state `s`, so is `{ω | Φ (stageN (w ω) k) ω}`. -/
theorem measurableSet_stage_dep_gen (w : Ω → ℕ → Step) (hw : Measurable w) (Φ : KState → Ω → Prop)
    (hΦ : ∀ s, MeasurableSet {ω | Φ s ω}) (k : ℕ) : MeasurableSet {ω | Φ (stageN (w ω) k) ω} := by
  let ext : (Fin k → Step) → ℕ → Step := fun a i => if h : i < k then a ⟨i, h⟩ else Step.east
  have hr : Measurable fun ω : Ω => fun i : Fin k => w ω i :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℕ)).comp hw
  have : {ω | Φ (stageN (w ω) k) ω} =
      ⋃ a : Fin k → Step, {ω | (fun i : Fin k => w ω i) = a} ∩ {ω | Φ (stageN (ext a) k) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun i => w ω i, rfl, ?_⟩
      have : stageN (ext fun i : Fin k => w ω i) k = stageN (w ω) k :=
        stageN_congr fun i hi => by simp [ext, hi]
      rw [this]; exact h
    · rintro ⟨a, ha, h⟩
      have : stageN (ext fun i : Fin k => w ω i) k = stageN (w ω) k :=
        stageN_congr fun i hi => by simp [ext, hi]
      rw [← ha] at h
      rw [this] at h; exact h
  rw [this]
  exact MeasurableSet.iUnion fun a => (hr (measurableSet_singleton a)).inter (hΦ _)

/-- The finite trace of a family of edge sets with measurable level sets is measurable. -/
theorem measurable_trace_gen {D : Ω → Set ℕ} (hD : ∀ e, MeasurableSet {ω | e ∈ D ω}) (L : ℕ) :
    Measurable fun ω : Ω => fun i : Fin L => decide ((i : ℕ) ∈ D ω) :=
  measurable_pi_iff.2 fun i => measurable_to_bool (by
    have : (fun ω : Ω => decide ((i : ℕ) ∈ D ω)) ⁻¹' {true} = {ω | (i : ℕ) ∈ D ω} := by
      ext ω; simp
    rw [this]; exact hD _)

/-- Truncated traces: a predicate that depends on `(D ω, Xm ω, ρ ω)` only through the traces below `L`. -/
theorem measurableSet_trace_dep {D Xm : Ω → Set ℕ} {ρ : Ω → ℕ}
    (hD : ∀ e, MeasurableSet {ω | e ∈ D ω}) (hX : ∀ e, MeasurableSet {ω | e ∈ Xm ω})
    (hρ : Measurable ρ) (L : ℕ) (Q : Set ℕ → Set ℕ → ℕ → Prop)
    (hQ : ∀ (D D' Xm Xm' : Set ℕ) (r : ℕ), (∀ e, e < L → (e ∈ D ↔ e ∈ D')) →
      (∀ e, e < L → (e ∈ Xm ↔ e ∈ Xm')) → (Q D Xm r ↔ Q D' Xm' r)) :
    MeasurableSet {ω | Q (D ω) (Xm ω) (ρ ω)} := by
  let pat : Ω → (Fin L → Bool) × (Fin L → Bool) × ℕ := fun ω =>
    (fun i : Fin L => decide ((i : ℕ) ∈ D ω), fun i : Fin L => decide ((i : ℕ) ∈ Xm ω), ρ ω)
  have hpat : Measurable pat :=
    (measurable_trace_gen hD L).prodMk ((measurable_trace_gen hX L).prodMk hρ)
  let tr : (Fin L → Bool) → Set ℕ := fun u => {e | ∃ h : e < L, u ⟨e, h⟩ = true}
  have : {ω | Q (D ω) (Xm ω) (ρ ω)} = pat ⁻¹' {p | Q (tr p.1) (tr p.2.1) p.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, pat]
    refine hQ _ _ _ _ _ ?_ ?_
    · intro e he; have hh : e < L := he; simp [tr, hh]
    · intro e he; have hh : e < L := he; simp [tr, hh]
  rw [this]
  exact hpat (Set.to_countable _).measurableSet

/-- The radius-`r` readings of the stages, on a general parameter space. -/
theorem measurableSet_reading_gen (w : Ω → ℕ → Step) (hw : Measurable w) {D Xm : Ω → Set ℕ}
    {ρ : Ω → ℕ} (hD : ∀ e, MeasurableSet {ω | e ∈ D ω}) (hX : ∀ e, MeasurableSet {ω | e ∈ Xm ω})
    (hρ : Measurable ρ) (k r : ℕ) (c : BallClass) :
    MeasurableSet {ω | IsBallAtSub r (stageN (w ω) k) (D ω) (Xm ω) (2 * ρ ω) c} := by
  refine measurableSet_stage_dep_gen w hw (fun s ω => IsBallAtSub r s (D ω) (Xm ω) (2 * ρ ω) c)
    (fun s => ?_) k
  exact measurableSet_trace_dep (D := D) (Xm := Xm) (ρ := ρ) hD hX hρ s.E.length
    (fun D Xm e => IsBallAtSub r s D Xm (2 * e) c)
    (fun D D' Xm Xm' e hD' hX' => isBallAtSub_congr hD' hX' r c)

/-- **`ballOfSub` is measurable on a general parameter space.** -/
theorem measurable_ballOfSub_gen (w : Ω → ℕ → Step) (hw : Measurable w) {D Xm : Ω → Set ℕ}
    {ρ : Ω → ℕ} (hD : ∀ e, MeasurableSet {ω | e ∈ D ω}) (hX : ∀ e, MeasurableSet {ω | e ∈ Xm ω})
    (hρ : Measurable ρ) :
    Measurable fun ω => ballOfSub (w ω) (D ω) (Xm ω) (ρ ω) :=
  measurable_ballLim (P := fun k r c => {ω | IsBallAtSub r (stageN (w ω) k) (D ω) (Xm ω) (2 * ρ ω) c})
    (measurableSet_reading_gen w hw hD hX hρ) (fun _ _ _ _ _ h h' => isBallAtSub_unique h h')

section KSubDMPart

open DirectedDistances.PlanarMap (DirectedMapWithMissing)

variable {s : KState} {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {D Xm D' Xm' : Set ℕ} {o : ℕ}

/-- A `KSubDM` witness for `(D, Xm)` is one for `(D', Xm')` if they agree below `s.E.length`. -/
def ksubDMCongr (K : KSubDM s D Xm o M) (hD : ∀ e, e < s.E.length → (e ∈ D ↔ e ∈ D'))
    (hX : ∀ e, e < s.E.length → (e ∈ Xm ↔ e ∈ Xm')) : KSubDM s D' Xm' o M where
  e := K.e.trans (Equiv.subtypeEquivRight fun d => by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hD _ (by omega)).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hD _ (by omega)).2 h2⟩)
  edgeInv x := by simpa using K.edgeInv x
  rot x := by
    obtain ⟨m, hm, e1, mn⟩ := K.rot x
    refine ⟨m, hm, by simpa using e1, fun j hj hjm y hy hy' => mn j hj hjm y (by simpa using hy) ?_⟩
    exact ⟨hy'.1, (hD _ (by omega)).2 hy'.2⟩
  missing x := by
    have h := K.missing x
    have hl := (K.e x).2.1
    simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
    rw [h, hX _ (by omega)]
  tail x := by simpa using K.tail x
  outer := by simpa using K.outer

theorem nonempty_ksubDM_congr (hD : ∀ e, e < s.E.length → (e ∈ D ↔ e ∈ D'))
    (hX : ∀ e, e < s.E.length → (e ∈ Xm ↔ e ∈ Xm')) :
    Nonempty (KSubDM s D Xm o M) ↔ Nonempty (KSubDM s D' Xm' o M) :=
  ⟨fun ⟨K⟩ => ⟨ksubDMCongr K hD hX⟩,
    fun ⟨K⟩ => ⟨ksubDMCongr K (fun e he => (hD e he).symm) (fun e he => (hX e he).symm)⟩⟩

end KSubDMPart

/-! ### `MapWM.ofRel` -/

/-- The σ-algebra of `MapWM` is discrete. -/
instance instDiscreteMeasurableSpaceMapWM : DiscreteMeasurableSpace MapWM :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The σ-algebra of `Option MapWM` is discrete. -/
instance instDiscreteMeasurableSpaceOptionMapWM : DiscreteMeasurableSpace (Option MapWM) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

open DirectedDistances.PlanarMap (DirectedMapWithMissing)

/-- "Some planar acyclic representative satisfies `R` and has class `c`". -/
def OfRelHas (R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop) (c : MapWM) : Prop :=
  ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
    (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c

theorem ofRel_eq_some_iff (R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop) (c : MapWM) :
    MapWM.ofRel R = some c ↔ OfRelHas R c ∧ ∀ c', OfRelHas R c' → c' = c := by
  classical
  unfold MapWM.ofRel
  by_cases h : ∃! c, OfRelHas R c
  · simp only [OfRelHas] at h
    simp only [h, ↓reduceDIte]
    constructor
    · intro hc
      have hc' : h.choose = c := Option.some.inj hc
      subst hc'
      exact ⟨h.choose_spec.1, fun c' hc'' => h.choose_spec.2 c' hc''⟩
    · rintro ⟨h1, h2⟩
      exact congrArg some (h2 _ h.choose_spec.1)
  · simp only [OfRelHas] at h
    simp only [h, ↓reduceDIte]
    constructor
    · intro hc; exact absurd hc (by simp)
    · rintro ⟨h1, h2⟩
      exact absurd ⟨c, h1, fun y hy => h2 y hy⟩ h

/-- `MapWM.ofRel` of a measurably varying relation is measurable. -/
theorem measurable_ofRel {R : Ω → (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop}
    (hR : ∀ N M, MeasurableSet {ω | R ω N M}) :
    Measurable fun ω => MapWM.ofRel (R ω) := by
  have hHas : ∀ c, MeasurableSet {ω | OfRelHas (R ω) c} := by
    intro c
    have : {ω | OfRelHas (R ω) c} = ⋃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), {ω | R ω N M ∧ MapWM.mk M hM = c} := by
      ext ω
      simp only [OfRelHas, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [this]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun hM => ?_
    by_cases hc : MapWM.mk M hM = c
    · simpa [hc] using hR N M
    · simp [hc]
  have hsome : ∀ c, MeasurableSet {ω | MapWM.ofRel (R ω) = some c} := by
    intro c
    have : {ω | MapWM.ofRel (R ω) = some c} =
        {ω | OfRelHas (R ω) c} ∩ ⋂ c' : MapWM, ({ω | OfRelHas (R ω) c'}ᶜ ∪ {_ω | c' = c}) := by
      ext ω
      simp only [ofRel_eq_some_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c' => by
          by_cases h : OfRelHas (R ω) c'
          · exact Or.inr (h2 c' h)
          · exact Or.inl h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun c' h => (h2 c').resolve_left (fun hh => hh h)⟩
    rw [this]
    exact (hHas c).inter (MeasurableSet.iInter fun c' => (hHas c').compl.union (MeasurableSet.const _))
  refine measurable_to_countable' (fun x => ?_)
  cases x with
  | none =>
    have : (fun ω => MapWM.ofRel (R ω)) ⁻¹' {none} =
        (⋃ c : MapWM, {ω | MapWM.ofRel (R ω) = some c})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      constructor
      · intro h c hc; rw [h] at hc; exact absurd hc (by simp)
      · intro h
        cases hh : MapWM.ofRel (R ω) with
        | none => rfl
        | some c => exact absurd hh (h c)
    rw [this]
    exact (MeasurableSet.iUnion hsome).compl
  | some c => exact hsome c

/-- The class of the restrictions `KSubDM` of the stages to the edge set `D ω`, rooted at `o ω`, is a
measurable function of `ω` (the form of `sliceMap`). -/
theorem measurable_ofRel_ksubDM (w : Ω → ℕ → Step) (hw : Measurable w) {D : Ω → Set ℕ}
    (hD : ∀ e, MeasurableSet {ω | e ∈ D ω}) {o : Ω → ℕ} (ho : Measurable o) :
    Measurable fun ω => MapWM.ofRel fun _ M =>
      ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (w ω) k) (D ω) ∅ (o ω) M) := by
  refine measurable_ofRel (fun N M => ?_)
  refine measurableSet_eventually (S := fun k => {ω | Nonempty (KSubDM (stageN (w ω) k) (D ω) ∅ (o ω) M)})
    (fun k => ?_)
  refine measurableSet_stage_dep_gen w hw
    (fun s ω => Nonempty (KSubDM s (D ω) ∅ (o ω) M)) (fun s => ?_) k
  exact measurableSet_trace_dep (D := D) (Xm := fun _ => ∅) (ρ := o) hD (fun e => MeasurableSet.empty)
    ho s.E.length (fun D Xm e => Nonempty (KSubDM s D Xm e M))
    (fun D D' Xm Xm' e hD' hX' => nonempty_ksubDM_congr hD' hX')

/-- `sliceMap` as a measurable function of the walk and the path data. -/
theorem measurable_sliceMap_gen (w : Ω → ℕ → Step) (hw : Measurable w) (p q : Ω → ℕ → ℕ)
    (θ : Ω → ℕ × ℕ) (R : Ω → Set ℕ) (o : Ω → ℕ)
    (hD : ∀ e, MeasurableSet {ω | e ∈ ({e | ∃ t < (θ ω).1, p ω t = e} ∪ {e | ∃ t < (θ ω).2, q ω t = e} ∪
      {e | ∃ f ∈ R ω, faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} : Set ℕ)})
    (ho : Measurable o) :
    Measurable fun ω => sliceMap (w ω) (p ω) (q ω) (θ ω) (R ω) (o ω) :=
  measurable_ofRel_ksubDM w hw hD ho

end BipolarBusemann.Internal.Section4
