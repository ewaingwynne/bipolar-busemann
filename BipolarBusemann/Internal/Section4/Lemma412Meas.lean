module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceMeasGeod
public import BipolarBusemann.Internal.Section4.SliceMeasEvent
public import BipolarBusemann.Internal.Section4.SliceMeasKonig
public import BipolarBusemann.Internal.Section4.SliceMeasPath
public import BipolarBusemann.Internal.Section4.QBusLimVtx
public import BipolarBusemann.Internal.Section4.CoalMainY
public import BipolarBusemann.Internal.Section4.LocFinOut
public import BipolarBusemann.Internal.Section4.Lemma412Prod
public import BipolarBusemann.Frozen.Quadrant.qGeodY
public import BipolarBusemann.Frozen.Quadrant.sliceH
public import BipolarBusemann.Frozen.Infinite.yVtx

/-!
# `lemma_4_12` (packet T6bF-pre), part 5: measurability of the slices `H^q_k`

The `y`-analogue of `QGeodMeasAE`/`aemeasurable_sliceG_shift`, directly for the one-sided walk law `lawN`:

* `qGeodYMeas_of_locFinOut`: a measurable version of `ζ ↦ qGeodY left X ζ k` from a.s. finite out-degrees and a.s.
  existence of the geodesic (the Borel graph of the infinite geodesics of `qGeodMeasAE_of_geodEdges`, with the
  starting vertex `yVtx ζ k`);
* `sliceOfPathsH`, `measurable_sliceOfPathsH_gen`: the body of `sliceH` is a measurable function of the paths;
* `aemeasurable_sliceH_lawN`: `ζ ↦ sliceH left X ζ k` is `W.lawN`-a.e. measurable (existence of `qGeodY` and
  `LocFinOut` are transferred from `lawZ` to `lawN` by `ae_lawN_of_ae_lawZ_shift0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- A measurable version of the q-most geodesic from `y_k` under a law on one-sided walks. -/
def QGeodYMeas (μ : Measure (ℕ → Step)) (X : XDPKind) (left : Bool) (k : ℕ) : Prop :=
  ∃ g : (ℕ → Step) → ℕ → ℕ, Measurable g ∧ ∀ᵐ ζ ∂μ, qGeodY left X ζ k = some (g ζ)

theorem qGeodYMeas_of_locFinOut {μ : Measure (ℕ → Step)} {X : XDPKind} (left : Bool) (k : ℕ)
    (hLF : ∀ᵐ ζ ∂μ, LocFinOut ζ) (hsome : ∀ᵐ ζ ∂μ, (qGeodY left X ζ k).isSome) :
    QGeodYMeas μ X left k := by
  classical
  -- the measurable sets `S e`: "`e` lies on an infinite geodesic from `y_k`"
  let S : ℕ → Set (ℕ → Step) := fun e =>
    ⋃ x : ℕ, {ζ | yVtx ζ k = some x} ∩ GeodEdgeEvent X x e
  have hSm : ∀ e, MeasurableSet (S e) := fun e =>
    MeasurableSet.iUnion fun x => (qbMeasOpt_yVtx k x).inter (measurableSet_geodEdgeEvent X x e)
  have hSae : ∀ᵐ ζ ∂μ, ∀ e : ℕ, ∀ x : ℕ, yVtx ζ k = some x → (e ∈ geodEdgesAt X ζ x ↔ ζ ∈ S e) := by
    filter_upwards [hLF] with ζ hζ e x hx
    rw [← mem_geodEdgeEvent_iff hζ X x e]
    simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨x, hx, h⟩
    · rintro ⟨x', hx', h⟩
      rw [hx] at hx'
      cases Option.some.inj hx'
      exact h
  have hw : Measurable fun ω : (ℕ → Step) × (ℕ → ℕ) => ω.1 := measurable_fst
  have hp : Measurable fun ω : (ℕ → Step) × (ℕ → ℕ) => ω.2 := measurable_snd
  let Bv : ℕ → Set ((ℕ → Step) × (ℕ → ℕ)) := fun v =>
    {ω | IsInfGeodesic X ω.1 v ω.2} ∩ ⋂ e : ℕ, ({ω | ω.1 ∈ S e}ᶜ ∪
      {ω | e ∈ BetweenEdgesHalf ω.1 (Set.range ω.2) (barrierOf left ω.1 v) (!left)})
  let B : Set ((ℕ → Step) × (ℕ → ℕ)) :=
    ⋃ v : ℕ, {ω | yVtx ω.1 k = some v} ∩ Bv v
  have hBm : MeasurableSet B := by
    refine MeasurableSet.iUnion fun v => ?_
    refine (hw (qbMeasOpt_yVtx k v)).inter ?_
    refine (measurableSet_isInfGeodesic_gen hw X v hp).inter (MeasurableSet.iInter fun e => ?_)
    exact ((measurable_fst (hSm e)).compl).union
      (measurableSet_betweenEdgesHalf_gen hw (P := fun ω => Set.range ω.2)
        (B := fun ω => barrierOf left ω.1 v)
        (measurableSet_range_gen (p := fun ω : (ℕ → Step) × (ℕ → ℕ) => ω.2) hp)
        (measurableSet_barrier_gen hw left v) (!left) e)
  have hae : ∀ᵐ ζ ∂μ, (qGeodY left X ζ k).isSome ∧ ∀ e : ℕ, ∀ x : ℕ,
      yVtx ζ k = some x → (e ∈ geodEdgesAt X ζ x ↔ ζ ∈ S e) := by
    filter_upwards [hsome, hSae] with ζ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hT : ∀ ζ ∈ Nᶜ, (qGeodY left X ζ k).isSome ∧ ∀ e : ℕ, ∀ x : ℕ,
      yVtx ζ k = some x → (e ∈ geodEdgesAt X ζ x ↔ ζ ∈ S e) := by
    intro ζ hζ
    by_contra h
    exact hζ (hNsub h)
  have hkey : ∀ ζ ∈ Nᶜ, ∃ v p, yVtx ζ k = some v ∧ qGeodFrom left X ζ v = some p ∧
      ∀ p', (ζ, p') ∈ B ↔ IsQMostGeodesic left X ζ v p' := by
    intro ζ hζ
    obtain ⟨hs, hS⟩ := hT ζ hζ
    unfold qGeodY at hs
    cases hx : yVtx ζ k with
    | none => simp [hx] at hs
    | some v =>
      simp only [hx, Option.bind_some] at hs
      cases hq : qGeodFrom left X ζ v with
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
            by_cases hSe : ζ ∈ S e
            · exact Or.inr (h2 ((hS e v hx).2 hSe))
            · exact Or.inl hSe⟩
  obtain ⟨g, hg, hgB⟩ := exists_measurable_selector_of_unique B hBm Nᶜ hNm.compl (by
    intro ζ hζ
    obtain ⟨v, p, hx, hq, hiff⟩ := hkey ζ hζ
    obtain ⟨h1, h2⟩ := qGeodFrom_spec' hq
    exact ⟨p, (hiff p).2 h1, fun p' hp' => h2 p' ((hiff p').1 hp')⟩)
  refine ⟨g, hg, ?_⟩
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hN0 : ∀ᵐ ζ ∂μ, ζ ∈ Nᶜ)] with ζ hζ
  obtain ⟨v, p, hx, hq, hiff⟩ := hkey ζ hζ
  obtain ⟨h1, h2⟩ := qGeodFrom_spec' hq
  have : g ζ = p := h2 _ ((hiff _).1 (hgB ζ hζ))
  simp [qGeodY, hx, hq, this]

/-! ### The body of `sliceH` -/

/-- The face region of `sliceH` once the paths `p`, `q` are fixed. -/
def sliceHRegion (ζ : ℕ → Step) (p q : ℕ → ℕ) : Set ℕ :=
  {f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
    {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) true}

/-- The body of `sliceH` once the geodesics `p`, `q` are fixed. -/
def sliceOfPathsH (ζ : ℕ → Step) (p q : ℕ → ℕ) : Option MapWM :=
  (coalescence? p q).bind fun θ => sliceMap ζ p q θ (sliceHRegion ζ p q) (2 * p 0 + 1)

theorem sliceH_eq_sliceOfPathsH {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k)
    {p q : ℕ → ℕ} (hp : qGeodY left X ζ (k - 1) = some p) (hq : qGeodY left X ζ k = some q) :
    sliceH left X ζ k = sliceOfPathsH ζ p q := by
  simp only [sliceH, hk, if_true, hp, hq, Option.bind_some, sliceOfPathsH, sliceHRegion]

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℕ → Step}

theorem measurableSet_sliceHRegion_gen (hw : Measurable w) {p q : Ω → ℕ → ℕ} (hp : Measurable p)
    (hq : Measurable q) (f : ℕ) : MeasurableSet {ω | f ∈ sliceHRegion (w ω) (p ω) (q ω)} := by
  have hB : ∀ x e, MeasurableSet {ω | e ∈ leftPathEdgesHalf (w ω) x} := fun x e =>
    measurableSet_barrier_gen hw false x e
  have h1 : MeasurableSet {ω | ∃ x, edgeEnd (w ω) (p ω 0) false = some x ∧
      f ∈ BetweenFacesHalf (w ω) (Set.range (p ω)) (leftPathEdgesHalf (w ω) x) true} := by
    have : {ω | ∃ x, edgeEnd (w ω) (p ω 0) false = some x ∧
        f ∈ BetweenFacesHalf (w ω) (Set.range (p ω)) (leftPathEdgesHalf (w ω) x) true} =
        ⋃ x : ℕ, {ω | edgeEnd (w ω) (p ω 0) false = some x} ∩
          {ω | f ∈ BetweenFacesHalf (w ω) (Set.range (p ω)) (leftPathEdgesHalf (w ω) x) true} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_edgeEnd_comp hw ((measurable_pi_apply 0).comp hp) false x).inter
        (measurableSet_betweenFacesHalf_gen hw (P := fun ω => Set.range (p ω)) (B := fun ω => leftPathEdgesHalf (w ω) x)
          (measurableSet_range_gen hp) (hB x) true f)
  have h2 : MeasurableSet {ω | ∃ x, edgeEnd (w ω) (q ω 0) false = some x ∧
      f ∉ BetweenFacesHalf (w ω) (Set.range (q ω)) (leftPathEdgesHalf (w ω) x) true} := by
    have : {ω | ∃ x, edgeEnd (w ω) (q ω 0) false = some x ∧
        f ∉ BetweenFacesHalf (w ω) (Set.range (q ω)) (leftPathEdgesHalf (w ω) x) true} =
        ⋃ x : ℕ, {ω | edgeEnd (w ω) (q ω 0) false = some x} ∩
          {ω | f ∈ BetweenFacesHalf (w ω) (Set.range (q ω)) (leftPathEdgesHalf (w ω) x) true}ᶜ := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_edgeEnd_comp hw ((measurable_pi_apply 0).comp hq) false x).inter
        (measurableSet_betweenFacesHalf_gen hw (P := fun ω => Set.range (q ω)) (B := fun ω => leftPathEdgesHalf (w ω) x)
          (measurableSet_range_gen hq) (hB x) true f).compl
  exact h1.inter h2

theorem measurable_sliceOfPathsH_gen (hw : Measurable w) {p q : Ω → ℕ → ℕ} (hp : Measurable p)
    (hq : Measurable q) : Measurable fun ω => sliceOfPathsH (w ω) (p ω) (q ω) := by
  refine measurable_bind_coalescence hp hq (fun θ => ?_)
  have hinit : ∀ (r : Ω → ℕ → ℕ), Measurable r → ∀ (n e : ℕ),
      MeasurableSet {ω | ∃ t < n, r ω t = e} := by
    intro r hr n e
    have : {ω | ∃ t < n, r ω t = e} = ⋃ t ∈ Finset.range n, {ω | r ω t = e} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun t _ =>
      (measurable_pi_apply t |>.comp hr) (measurableSet_singleton e)
  refine measurable_sliceMap_gen w hw p q (fun _ => θ)
    (fun ω => sliceHRegion (w ω) (p ω) (q ω))
    (fun ω => 2 * p ω 0 + 1) (fun e => ?_)
    ((measurable_const.mul ((measurable_pi_apply 0).comp hp)).add measurable_const)
  have : {ω | e ∈ ({e | ∃ t < θ.1, p ω t = e} ∪ {e | ∃ t < θ.2, q ω t = e} ∪
      {e | ∃ f ∈ sliceHRegion (w ω) (p ω) (q ω),
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} : Set ℕ)} =
      ({ω | ∃ t < θ.1, p ω t = e} ∪ {ω | ∃ t < θ.2, q ω t = e}) ∪
      {ω | ∃ f ∈ sliceHRegion (w ω) (p ω) (q ω),
        faceSideHalf (w ω) e false = some f ∨ faceSideHalf (w ω) e true = some f} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [this]
  exact ((hinit p hp _ e).union (hinit q hq _ e)).union
    (measurableSet_bordering_gen hw (F := fun ω => sliceHRegion (w ω) (p ω) (q ω))
      (measurableSet_sliceHRegion_gen hw hp hq) e)

end Meas

/-- **`ζ ↦ sliceH left X ζ k` is `lawN`-a.e. measurable.** -/
theorem aemeasurable_sliceH_lawN (W : Weights) (X : XDPKind) (left : Bool) (k : ℕ) :
    AEMeasurable (fun ζ : ℕ → Step => sliceH left X ζ k) W.lawN := by
  by_cases hk : 1 ≤ k
  · have hLF : ∀ᵐ ζ ∂W.lawN, LocFinOut ζ := ae_lawN_of_ae_lawZ_shift0 W (ae_locFinOut W)
    have hsome : ∀ᵐ ζ ∂W.lawN, ∀ j : ℕ, (qGeodY left X ζ j).isSome :=
      ae_lawN_of_ae_lawZ_shift0 W (Q := fun ζ => ∀ j : ℕ, (qGeodY left X ζ j).isSome)
        (ae_qGeodY_isSome W X left)
    have h1 : QGeodYMeas W.lawN X left (k - 1) :=
      qGeodYMeas_of_locFinOut left (k - 1) hLF (hsome.mono fun ζ h => h (k - 1))
    have h2 : QGeodYMeas W.lawN X left k := qGeodYMeas_of_locFinOut left k hLF (hsome.mono fun ζ h => h k)
    obtain ⟨g₁, hg₁, hae₁⟩ := h1
    obtain ⟨g₂, hg₂, hae₂⟩ := h2
    refine ⟨fun ζ => sliceOfPathsH ζ (g₁ ζ) (g₂ ζ), measurable_sliceOfPathsH_gen (w := fun ζ => ζ) measurable_id hg₁ hg₂, ?_⟩
    filter_upwards [hae₁, hae₂] with ζ h1 h2
    exact sliceH_eq_sliceOfPathsH hk h1 h2
  · have : (fun ζ : ℕ → Step => sliceH left X ζ k) = fun _ => none := by
      funext ζ; simp [sliceH, hk]
    rw [this]
    exact aemeasurable_const

end BipolarBusemann.Internal.Section4

end

end
