module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceMeasKonig

/-!
# C3b-factor: the geodesic edge sets are measurable when the out-degrees are finite

`ExtEvent X x s` is the event that the finite list of edges `s` extends to a geodesic path from `x` of every
length; it is a countable intersection of countable unions of finite-path events, hence measurable.  By
König's lemma (`exists_isInfGeodesic_of_extendible`), for a walk with `LocFinOut ζ` the edge `e` lies on an
infinite geodesic from `x` iff some list through `e` is extendible (`mem_geodEdgeEvent_iff`).  Hence
`geodEdgesMeasAE_of_locFinOut`: `GeodEdgesMeasAE μ X k` holds as soon as the out-degrees of
`M_{0,∞}` along `shiftSeq ξ 0` are a.s. finite.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The path with the edges of a list (and `0` beyond). -/
def pathOfList (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- "The list `s` extends to a geodesic path from `x` of every length." -/
def ExtEvent (X : XDPKind) (x : ℕ) (s : List ℕ) : Set (ℕ → Step) :=
  {ζ | ∀ N, s.length ≤ N → ∃ t : List ℕ, t.length = N ∧ GeodPre X ζ x N (pathOfList t) ∧
    ∀ i, i < s.length → pathOfList t i = pathOfList s i}

/-- "The edge `e` lies on a list that extends to geodesic paths of every length." -/
def GeodEdgeEvent (X : XDPKind) (x e : ℕ) : Set (ℕ → Step) :=
  ⋃ s : List ℕ, {_ζ | ∃ i, i < s.length ∧ pathOfList s i = e} ∩ ExtEvent X x s

theorem measurableSet_extEvent (X : XDPKind) (x : ℕ) (s : List ℕ) :
    MeasurableSet (ExtEvent X x s) := by
  have : ExtEvent X x s = ⋂ N : ℕ, {ζ | s.length ≤ N → ζ ∈ ⋃ t : List ℕ,
      {_ζ | t.length = N ∧ ∀ i, i < s.length → pathOfList t i = pathOfList s i} ∩
        {ζ | GeodPre X ζ x N (pathOfList t)}} := by
    ext ζ
    simp only [ExtEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h N hN
      obtain ⟨t, h1, h2, h3⟩ := h N hN
      exact ⟨t, ⟨h1, h3⟩, h2⟩
    · intro h N hN
      obtain ⟨t, ⟨h1, h3⟩, h2⟩ := h N hN
      exact ⟨t, h1, h2, h3⟩
  rw [this]
  refine MeasurableSet.iInter fun N => measurableSet_imp_const _ (MeasurableSet.iUnion fun t => ?_)
  exact (MeasurableSet.const _).inter
    (measurableSet_geodPre_gen (w := fun ζ : ℕ → Step => ζ) measurable_id X x N
      (p := fun _ => pathOfList t) measurable_const)

theorem measurableSet_geodEdgeEvent (X : XDPKind) (x e : ℕ) : MeasurableSet (GeodEdgeEvent X x e) :=
  MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter (measurableSet_extEvent X x s)

/-- For walks with finite out-degrees, the event is exactly "`e` lies on an infinite geodesic from `x`". -/
theorem mem_geodEdgeEvent_iff {ζ : ℕ → Step} (hLF : LocFinOut ζ) (X : XDPKind) (x e : ℕ) :
    ζ ∈ GeodEdgeEvent X x e ↔ e ∈ geodEdgesAt X ζ x := by
  simp only [GeodEdgeEvent, ExtEvent, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨i, hi, hie⟩, hext⟩
    obtain ⟨P, hP, hPs⟩ := exists_isInfGeodesic_of_extendible (n := s.length) (p := pathOfList s) hLF
      (fun N hN => by
        obtain ⟨t, -, ht, hts⟩ := hext N hN
        exact ⟨pathOfList t, ht, hts⟩)
    exact ⟨P, hP, i, by rw [hPs i hi, hie]⟩
  · rintro ⟨p, hp, i, rfl⟩
    refine ⟨(List.range (i + 1)).map p, ⟨i, by simp, by simp [pathOfList]⟩, fun N hN => ?_⟩
    refine ⟨(List.range N).map p, by simp, ?_, fun j hj => ?_⟩
    · have h1 := (isInfGeodesic_iff_geodPre.1 hp) N
      exact (geodPre_congr (fun j hj => by simp [pathOfList, hj])).1 h1
    · have hj' : j < N := lt_of_lt_of_le hj hN
      simp only [List.length_map, List.length_range] at hj
      simp [pathOfList, hj, hj']

/-- **The geodesic edge sets are a.e. measurable once out-degrees are a.s. finite.** -/
theorem geodEdgesMeasAE_of_locFinOut {μ : Measure (ℤ → Step)} (X : XDPKind) (k : ℤ)
    (hLF : ∀ᵐ ξ ∂μ, LocFinOut (shiftSeq ξ 0)) : GeodEdgesMeasAE μ X k := by
  intro e
  refine ⟨⋃ x : ℕ, {ξ | xk (shiftSeq ξ 0) k = some x} ∩ (fun ξ => shiftSeq ξ 0) ⁻¹' GeodEdgeEvent X x e,
    MeasurableSet.iUnion fun x => ((measurable_shiftSeq 0) (qbMeasOpt_xk k x)).inter
      ((measurable_shiftSeq 0) (measurableSet_geodEdgeEvent X x e)), ?_⟩
  filter_upwards [hLF] with ξ hξ x hx
  rw [← mem_geodEdgeEvent_iff hξ X x e]
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro h; exact ⟨x, hx, h⟩
  · rintro ⟨x', hx', h⟩
    rw [hx] at hx'
    cases Option.some.inj hx'
    exact h

end BipolarBusemann.Internal.Section4
