module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceMeasRegion
public import BipolarBusemann.Internal.Section4.QBusLimVtx
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic
public import BipolarBusemann.Frozen.Quadrant.qGeod
public import BipolarBusemann.Frozen.Quadrant.qGeodFrom
public import BipolarBusemann.Internal.Section4.SliceFactorSel
public import BipolarBusemann.Internal.Section4.SliceMeasPath
public import BipolarBusemann.Frozen.Infinite.rightPathEdgesHalf
public import BipolarBusemann.Frozen.Infinite.leftPathEdgesHalf

/-!
# C3b-factor: the Borel graph of the infinite geodesics

* `measurableSet_isInfGeodesic_gen`: `{ω | IsInfGeodesic X (w ω) v (p ω)}` is measurable for a measurable
  walk `w` and a measurable path `p` (distances: `measurableSet_dist_eq`).
* `measurableSet_barrier_gen`: the barrier edge sets `leftPathEdgesHalf`, `rightPathEdgesHalf` have
  measurable traces.
* `isQMostGeodesic_iff_subset`: `IsQMostGeodesic` is `IsInfGeodesic` together with the inclusion of the set
  `geodEdgesAt X ζ x` of edges of all infinite geodesics from `x` in the closed region between `p` and the
  barrier (the only quantification over paths).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℕ → Step}

theorem measurableSet_optEq_qb {g g' : (ℕ → Step) → Option ℕ} (hg : QbMeasOpt g) (hg' : QbMeasOpt g') :
    MeasurableSet {ζ | g ζ = g' ζ} := by
  have : {ζ | g ζ = g' ζ} = (⋃ n : ℕ, {ζ | g ζ = some n} ∩ {ζ | g' ζ = some n}) ∪
      ({ζ | g ζ = none} ∩ {ζ | g' ζ = none}) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    cases h : g ζ <;> cases h' : g' ζ <;> simp [eq_comm]
  rw [this]
  exact (MeasurableSet.iUnion fun n => (hg n).inter (hg' n)).union (hg.none_set.inter hg'.none_set)

theorem measurableSet_edgeEnd_comp (hw : Measurable w) {r : Ω → ℕ} (hr : Measurable r) (σ : Bool)
    (u : ℕ) : MeasurableSet {ω | edgeEnd (w ω) (r ω) σ = some u} := by
  have : {ω | edgeEnd (w ω) (r ω) σ = some u} = ⋃ e : ℕ, {ω | r ω = e} ∩ {ω | edgeEnd (w ω) e σ = some u} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun e => (hr (measurableSet_singleton e)).inter (hw (qbMeasOpt_edgeEnd e σ u))

theorem measurableSet_isInfGeodesic_gen (hw : Measurable w) (X : XDPKind) (v : ℕ)
    {p : Ω → ℕ → ℕ} (hp : Measurable p) : MeasurableSet {ω | IsInfGeodesic X (w ω) v (p ω)} := by
  have hpi : ∀ i, Measurable fun ω => p ω i := fun i => (measurable_pi_apply i).comp hp
  unfold IsInfGeodesic
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_edgeEnd_comp hw (hpi 0) false v).inter ?_
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) (MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun b => MeasurableSet.iInter fun hab => ?_)
  · have hact : MeasurableSet {ω | IsActiveEdge (w ω) (p ω i)} := by
      have : {ω | IsActiveEdge (w ω) (p ω i)} = ⋃ e : ℕ, {ω | p ω i = e} ∩ w ⁻¹' {ζ | IsActiveEdge ζ e} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iUnion fun e => ((hpi i) (measurableSet_singleton e)).inter
        (hw (measurableSet_isActiveEdge e))
    have heq : MeasurableSet {ω | edgeEnd (w ω) (p ω i) true = edgeEnd (w ω) (p ω (i + 1)) false} := by
      have : {ω | edgeEnd (w ω) (p ω i) true = edgeEnd (w ω) (p ω (i + 1)) false} =
          ⋃ e : ℕ, ⋃ e' : ℕ, {ω | p ω i = e} ∩ {ω | p ω (i + 1) = e'} ∩
            w ⁻¹' {ζ | edgeEnd ζ e true = edgeEnd ζ e' false} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun e' =>
        (((hpi i) (measurableSet_singleton e)).inter ((hpi (i + 1)) (measurableSet_singleton e'))).inter
          (hw (measurableSet_optEq_qb (qbMeasOpt_edgeEnd e true) (qbMeasOpt_edgeEnd e' false)))
    exact hact.inter heq
  · have : {ω | ∃ u v' : ℕ, edgeEnd (w ω) (p ω a) false = some u ∧ edgeEnd (w ω) (p ω b) true = some v' ∧
        XDPKind.dist (V := HalfPlane (w ω)) X u v' = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} =
        ⋃ u : ℕ, ⋃ v' : ℕ, {ω | edgeEnd (w ω) (p ω a) false = some u} ∩
          {ω | edgeEnd (w ω) (p ω b) true = some v'} ∩
          w ⁻¹' {ζ : ℕ → Step | XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ u) (hpOf ζ v') =
            (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, v', h1, h2, h3⟩; exact ⟨u, v', ⟨h1, h2⟩, h3⟩
      · rintro ⟨u, v', ⟨h1, h2⟩, h3⟩; exact ⟨u, v', h1, h2, h3⟩
    rw [this]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v' =>
      ((measurableSet_edgeEnd_comp hw (hpi a) false u).inter
        (measurableSet_edgeEnd_comp hw (hpi b) true v')).inter (hw (measurableSet_dist_eq X u v' _))

/-! ### Barriers -/

theorem qbMeasOpt_rightOutHalf (v : ℕ) : QbMeasOpt fun ζ => rightOutHalf ζ v :=
  qbMeasOpt_evLim fun _ s => s.rightOut v

theorem qbMeasOpt_rightPathHalf (n : ℕ) : ∀ v : ℕ, QbMeasOpt fun ζ => rightPathHalf ζ n v := by
  induction n with
  | zero => intro v; exact qbMeasOpt_rightOutHalf v
  | succ n ih =>
    intro v
    exact (qbMeasOpt_rightOutHalf v).bind fun e => (qbMeasOpt_edgeEnd e true).bind fun w => ih w

/-- The barrier of Definition 3.5: the rightmost directed path from `x` for `left = true`, the leftmost one
for `left = false`. -/
def barrierOf (left : Bool) (ζ : ℕ → Step) (x : ℕ) : Set ℕ :=
  if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x

theorem measurableSet_barrier_gen (hw : Measurable w) (left : Bool) (v e : ℕ) :
    MeasurableSet {ω | e ∈ barrierOf left (w ω) v} := by
  cases left
  · have : {ω | e ∈ barrierOf false (w ω) v} = ⋃ n : ℕ, w ⁻¹' {ζ | leftPathHalf ζ n v = some e} := by
      ext ω; simp [barrierOf, leftPathEdgesHalf]
    rw [this]
    exact MeasurableSet.iUnion fun n => hw (qbMeasOpt_leftPathHalf n v e)
  · have : {ω | e ∈ barrierOf true (w ω) v} = ⋃ n : ℕ, w ⁻¹' {ζ | rightPathHalf ζ n v = some e} := by
      ext ω; simp [barrierOf, rightPathEdgesHalf]
    rw [this]
    exact MeasurableSet.iUnion fun n => hw (qbMeasOpt_rightPathHalf n v e)

/-! ### The only quantification over paths -/

/-- The edges lying on some infinite geodesic from `x`. -/
def geodEdgesAt (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) : Set ℕ :=
  {e | ∃ p, IsInfGeodesic X ζ x p ∧ ∃ i, p i = e}

theorem isQMostGeodesic_iff_subset {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ} :
    IsQMostGeodesic left X ζ x p ↔ IsInfGeodesic X ζ x p ∧
      geodEdgesAt X ζ x ⊆ BetweenEdgesHalf ζ (Set.range p) (barrierOf left ζ x) (!left) := by
  unfold IsQMostGeodesic
  refine and_congr_right fun _ => ?_
  constructor
  · rintro h e ⟨p', hp', i, rfl⟩
    exact h p' hp' i
  · intro h p' hp' i
    exact h ⟨p', hp', i, rfl⟩

/-- If `qGeodFrom` is `some p`, then `p` is the unique q-most geodesic. -/
theorem qGeodFrom_spec' {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (h : qGeodFrom left X ζ x = some p) :
    IsQMostGeodesic left X ζ x p ∧ ∀ p', IsQMostGeodesic left X ζ x p' → p' = p := by
  classical
  unfold qGeodFrom at h
  by_cases hex : ∃! p, IsQMostGeodesic left X ζ x p
  · simp only [hex, ↓reduceDIte] at h
    have hp : hex.choose = p := Option.some.inj h
    rw [← hp]
    exact ⟨hex.choose_spec.1, fun p' hp' => hex.choose_spec.2 p' hp'⟩
  · simp only [hex, ↓reduceDIte] at h
    exact absurd h (by simp)

/-! ### A measurable version of `qGeod` from the measurability of the geodesic edge sets -/

/-- The hypothesis of `qGeodMeasAE_of_geodEdges`: for every edge `e`, the event "`e` lies on an infinite
geodesic from `x_k`" is a.e. a measurable event of `ξ` (it is a Borel event by König's lemma on the locally
finite geodesic tree; this is not proved here). -/
def GeodEdgesMeasAE (μ : Measure (ℤ → Step)) (X : XDPKind) (k : ℤ) : Prop :=
  ∀ e : ℕ, ∃ S : Set (ℤ → Step), MeasurableSet S ∧ ∀ᵐ ξ ∂μ, ∀ x : ℕ,
    xk (shiftSeq ξ 0) k = some x → (e ∈ geodEdgesAt X (shiftSeq ξ 0) x ↔ ξ ∈ S)

/-- **A measurable version of `qGeod`** from the measurability of the geodesic edge sets: the graph of the
q-most geodesic is Borel once the quantification over paths is replaced by the a.e. measurable sets `S e`
(`isQMostGeodesic_iff_subset`), and a Borel set with singleton sections has a Borel selector
(`exists_measurable_selector_of_unique`). -/
theorem qGeodMeasAE_of_geodEdges {μ : Measure (ℤ → Step)} {X : XDPKind} (left : Bool) {k : ℤ}
    (hsome : ∀ᵐ ξ ∂μ, (qGeod left X (shiftSeq ξ 0) k).isSome) (hE : GeodEdgesMeasAE μ X k) :
    QGeodMeasAE μ X left k := by
  classical
  choose S hSm hSae using hE
  have hw : Measurable fun ω : (ℤ → Step) × (ℕ → ℕ) => shiftSeq ω.1 0 :=
    (measurable_shiftSeq 0).comp measurable_fst
  have hp : Measurable fun ω : (ℤ → Step) × (ℕ → ℕ) => ω.2 := measurable_snd
  let Bv : ℕ → Set ((ℤ → Step) × (ℕ → ℕ)) := fun v =>
    {ω | IsInfGeodesic X (shiftSeq ω.1 0) v ω.2} ∩ ⋂ e : ℕ, ({ω | ω.1 ∈ S e}ᶜ ∪
      {ω | e ∈ BetweenEdgesHalf (shiftSeq ω.1 0) (Set.range ω.2) (barrierOf left (shiftSeq ω.1 0) v) (!left)})
  let B : Set ((ℤ → Step) × (ℕ → ℕ)) :=
    ⋃ v : ℕ, {ω | xk (shiftSeq ω.1 0) k = some v} ∩ Bv v
  have hBm : MeasurableSet B := by
    refine MeasurableSet.iUnion fun v => ?_
    refine ((hw (qbMeasOpt_xk k v))).inter ?_
    refine (measurableSet_isInfGeodesic_gen hw X v hp).inter (MeasurableSet.iInter fun e => ?_)
    exact ((measurable_fst (hSm e)).compl).union
      (measurableSet_betweenEdgesHalf_gen hw (P := fun ω => Set.range ω.2)
        (B := fun ω => barrierOf left (shiftSeq ω.1 0) v) (measurableSet_range_gen (p := fun ω : (ℤ → Step) × (ℕ → ℕ) => ω.2) hp)
        (measurableSet_barrier_gen hw left v) (!left) e)
  have hae : ∀ᵐ ξ ∂μ, (qGeod left X (shiftSeq ξ 0) k).isSome ∧ ∀ e : ℕ, ∀ x : ℕ,
      xk (shiftSeq ξ 0) k = some x → (e ∈ geodEdgesAt X (shiftSeq ξ 0) x ↔ ξ ∈ S e) := by
    filter_upwards [hsome, ae_all_iff.2 hSae] with ξ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hT : ∀ ξ ∈ Nᶜ, (qGeod left X (shiftSeq ξ 0) k).isSome ∧ ∀ e : ℕ, ∀ x : ℕ,
      xk (shiftSeq ξ 0) k = some x → (e ∈ geodEdgesAt X (shiftSeq ξ 0) x ↔ ξ ∈ S e) := by
    intro ξ hξ
    by_contra h
    exact hξ (hNsub h)
  -- on `Nᶜ` the section of `B` is the singleton of the q-most geodesic
  have hkey : ∀ ξ ∈ Nᶜ, ∃ v p, xk (shiftSeq ξ 0) k = some v ∧ qGeodFrom left X (shiftSeq ξ 0) v = some p ∧
      ∀ p', (ξ, p') ∈ B ↔ IsQMostGeodesic left X (shiftSeq ξ 0) v p' := by
    intro ξ hξ
    obtain ⟨hs, hS⟩ := hT ξ hξ
    unfold qGeod at hs
    cases hx : xk (shiftSeq ξ 0) k with
    | none => simp [hx] at hs
    | some v =>
      simp only [hx, Option.bind_some] at hs
      cases hq : qGeodFrom left X (shiftSeq ξ 0) v with
      | none => simp [hq] at hs
      | some p =>
        refine ⟨v, p, rfl, hq, fun p' => ?_⟩
        rw [isQMostGeodesic_iff_subset]
        simp only [B, Bv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          Set.mem_union, Set.mem_compl_iff]
        constructor
        · rintro ⟨v', hv', h1, h2⟩
          have : v' = v := by rw [hx] at hv'; exact (Option.some.inj hv').symm
          subst this
          refine ⟨h1, fun e he => ?_⟩
          rcases h2 e with h | h
          · exact absurd ((hS e v' hx).1 he) h
          · exact h
        · rintro ⟨h1, h2⟩
          exact ⟨v, hx, h1, fun e => by
            by_cases hSe : ξ ∈ S e
            · exact Or.inr (h2 ((hS e v hx).2 hSe))
            · exact Or.inl hSe⟩
  obtain ⟨g, hg, hgB⟩ := exists_measurable_selector_of_unique B hBm Nᶜ hNm.compl (by
    intro ξ hξ
    obtain ⟨v, p, hx, hq, hiff⟩ := hkey ξ hξ
    obtain ⟨h1, h2⟩ := qGeodFrom_spec' hq
    exact ⟨p, (hiff p).2 h1, fun p' hp' => h2 p' ((hiff p').1 hp')⟩)
  refine ⟨g, hg, ?_⟩
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hN0 : ∀ᵐ ξ ∂μ, ξ ∈ Nᶜ)] with ξ hξ
  obtain ⟨v, p, hx, hq, hiff⟩ := hkey ξ hξ
  obtain ⟨h1, h2⟩ := qGeodFrom_spec' hq
  have : g ξ = p := h2 _ ((hiff _).1 (hgB ξ hξ))
  simp [qGeod, hx, hq, this]

end BipolarBusemann.Internal.Section4
