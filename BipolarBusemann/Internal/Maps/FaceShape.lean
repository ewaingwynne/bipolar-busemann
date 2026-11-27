module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.BipolarBoundaryData
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.faceType
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Internal.Maps.CycleChanges

/-!
# The face-shape lemma FS for bipolar maps (packet K2)

For `M : DirectedMapWithMissing D` with `FSHyp M` (no missing edges, planar, acyclic, one
source, one sink, both on the external face) we prove, by the double count over corners of design
section 5 (`Σ_f ext(f) = N - Σ_v sw(v)`, `χ = 2`):

* every `faceSucc`-cycle has exactly two extremal corners (changes of `tail` along `faceSucc`), so it is
  one forward run followed by one backward run (`face_shape`);
* every non-pole vertex has exactly two switch corners (changes of `tail` along `rot⁻¹`), so around it
  the darts form one out-block and one in-block (`vertex_shape`); poles have none;
* for the external face the forward run starts at the source and ends at the sink
  (`outer_shape`), its length is `leftLen M` and the backward run has length `rightLen M`.

A *corner* is a dart `d`, sitting at the vertex `dartHeadVertex M d`, between `d` and `faceSucc d`.
It is *extremal* when `tail d ↔ ¬ tail (faceSucc d)` and a *switch* otherwise; the switches at a vertex
are the changes of `tail` along `rot⁻¹` on its rotation cycle (a dart `x` at the vertex is the opposite
of the corner dart `edgeInv x`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace FaceShape

open CycleChanges Equiv

variable {D : Type*} [Fintype D] [DecidableEq D] {M : DirectedMapWithMissing D}

/-- A vertex with no incoming present edge (generic dart type; `IsSourceV` for `Fin N`). -/
def IsSrc (M : DirectedMapWithMissing D) (v : MapVertex M) : Prop := ¬ ∃ u, M.directedStep u v

/-- A vertex with no outgoing present edge (generic dart type; `IsSinkV` for `Fin N`). -/
def IsSnk (M : DirectedMapWithMissing D) (v : MapVertex M) : Prop := ¬ ∃ u, M.directedStep v u

/-- The hypotheses of the face-shape lemma: `IsBipolar` without the two conditions that the poles lie
on the external face, on an arbitrary finite dart type.  A map with a total orientation `fwd`
(exactly one of `d`, `edgeInv d` forward) is a map without missing edges and `tail := fwd`. -/
structure FSHyp (M : DirectedMapWithMissing D) : Prop where
  noMissing : ∀ d, ¬ M.missing d
  planar : M.toCombinatorialMap.IsPlanar
  acyclic : M.IsAcyclic
  exists_source : ∃ v, IsSrc M v ∧ ∀ w, IsSrc M w → w = v
  exists_sink : ∃ v, IsSnk M v ∧ ∀ w, IsSnk M w → w = v

theorem FSHyp.ofBipolar {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hB : IsBipolar M) :
    FSHyp M :=
  ⟨hB.noMissing, hB.planar, hB.acyclic, hB.exists_source, hB.exists_sink⟩

theorem phi_apply (M : DirectedMapWithMissing D) (d : D) :
    M.toCombinatorialMap.faceSucc d = M.toCombinatorialMap.rot⁻¹ (M.toCombinatorialMap.edgeInv d) :=
  rfl

theorem tail_edgeInv (hm : ∀ d, ¬ M.missing d) (d : D) :
    M.tail (M.toCombinatorialMap.edgeInv d) ↔ ¬ M.tail d := by
  have := M.tail_iff d (hm d)
  tauto

theorem vtx_rot_inv (M : DirectedMapWithMissing D) (x : D) :
    dartTailVertex M (M.toCombinatorialMap.rot⁻¹ x) = dartTailVertex M x :=
  Quotient.sound ⟨1, by simp⟩

theorem vtx_phi (M : DirectedMapWithMissing D) (x : D) :
    dartTailVertex M (M.toCombinatorialMap.faceSucc x) = dartHeadVertex M x :=
  vtx_rot_inv M _

theorem vtx_eq_iff (M : DirectedMapWithMissing D) (x y : D) :
    dartTailVertex M x = dartTailVertex M y ↔ M.toCombinatorialMap.rot.SameCycle x y :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot)

theorem step_of_tail (hm : ∀ d, ¬ M.missing d) {d : D} (h : M.tail d) :
    M.directedStep (dartTailVertex M d) (dartHeadVertex M d) :=
  ⟨d, hm d, h, rfl, rfl⟩

theorem head_edgeInv (M : DirectedMapWithMissing D) (d : D) :
    dartHeadVertex M (M.toCombinatorialMap.edgeInv d) = dartTailVertex M d := by
  unfold dartHeadVertex; rw [M.toCombinatorialMap.edgeInv_invol]; rfl

theorem sameCycle_iterate (π : Perm (D)) (x : D) (k : ℕ) : π.SameCycle x (π^[k] x) := by
  rw [Equiv.Perm.iterate_eq_pow]; exact sameCycle_of_pow k

/-- A face cycle cannot consist of forward darts only (acyclicity). -/
theorem not_all_tail (hA : M.IsAcyclic) (hm : ∀ d, ¬ M.missing d) (x : D)
    (h : ∀ y, M.toCombinatorialMap.faceSucc.SameCycle x y → M.tail y) : False := by
  set φ := M.toCombinatorialMap.faceSucc
  set v : ℕ → MapVertex M := fun k => dartTailVertex M (φ^[k] x) with hv
  have hstep : ∀ k, M.directedStep (v k) (v (k + 1)) := by
    intro k
    have e : v (k + 1) = dartHeadVertex M (φ^[k] x) := by
      simp only [hv, Function.iterate_succ_apply']; exact vtx_phi M _
    rw [e]
    exact step_of_tail hm (h _ (sameCycle_iterate φ x k))
  have htg : ∀ k, Relation.TransGen M.directedStep (v 0) (v (k + 1)) := by
    intro k
    induction k with
    | zero => exact Relation.TransGen.single (hstep 0)
    | succ k ih => exact ih.tail (hstep (k + 1))
  have hn := minimalPeriod_pos φ x
  have := htg (Function.minimalPeriod φ x - 1)
  rw [Nat.sub_add_cancel hn] at this
  have hper : v (Function.minimalPeriod φ x) = v 0 := by
    simp only [hv, Function.iterate_minimalPeriod, Function.iterate_zero, id]
  rw [hper] at this
  exact hA _ this

/-- A face cycle cannot consist of backward darts only (acyclicity). -/
theorem not_all_not_tail (hA : M.IsAcyclic) (hm : ∀ d, ¬ M.missing d) (x : D)
    (h : ∀ y, M.toCombinatorialMap.faceSucc.SameCycle x y → ¬ M.tail y) : False := by
  set φ := M.toCombinatorialMap.faceSucc
  set v : ℕ → MapVertex M := fun k => dartTailVertex M (φ^[k] x) with hv
  have hstep : ∀ k, M.directedStep (v (k + 1)) (v k) := by
    intro k
    have hb := h _ (sameCycle_iterate φ x k)
    have ht : M.tail (M.toCombinatorialMap.edgeInv (φ^[k] x)) := (tail_edgeInv hm _).mpr hb
    have := step_of_tail hm ht
    rw [head_edgeInv] at this
    have e : dartTailVertex M (M.toCombinatorialMap.edgeInv (φ^[k] x)) = v (k + 1) := by
      simp only [hv, Function.iterate_succ_apply']; rw [vtx_phi]; rfl
    rwa [e] at this
  have htg : ∀ k, Relation.TransGen M.directedStep (v (k + 1)) (v 0) := by
    intro k
    induction k with
    | zero => exact Relation.TransGen.single (hstep 0)
    | succ k ih => exact Relation.TransGen.head (hstep (k + 1)) ih
  have hn := minimalPeriod_pos φ x
  have := htg (Function.minimalPeriod φ x - 1)
  rw [Nat.sub_add_cancel hn] at this
  have hper : v (Function.minimalPeriod φ x) = v 0 := by
    simp only [hv, Function.iterate_minimalPeriod, Function.iterate_zero, id]
  rw [hper] at this
  exact hA _ this

theorem face_nonconst (hA : M.IsAcyclic) (hm : ∀ d, ¬ M.missing d) (x : D) :
    ∃ p q, M.toCombinatorialMap.faceSucc.SameCycle x p ∧
      M.toCombinatorialMap.faceSucc.SameCycle x q ∧ M.tail p ∧ ¬ M.tail q := by
  by_cases h1 : ∃ p, M.toCombinatorialMap.faceSucc.SameCycle x p ∧ M.tail p
  · by_cases h2 : ∃ q, M.toCombinatorialMap.faceSucc.SameCycle x q ∧ ¬ M.tail q
    · obtain ⟨p, hp, hpt⟩ := h1
      obtain ⟨q, hq, hqt⟩ := h2
      exact ⟨p, q, hp, hq, hpt, hqt⟩
    · push_neg at h2
      exact (not_all_tail hA hm x h2).elim
  · push_neg at h1
    exact (not_all_not_tail hA hm x h1).elim

theorem notSink_iff (hm : ∀ d, ¬ M.missing d) (x : D) :
    ¬ IsSnk M (dartTailVertex M x) ↔ ∃ y, M.toCombinatorialMap.rot.SameCycle x y ∧ M.tail y := by
  unfold IsSnk
  rw [not_not]
  constructor
  · rintro ⟨u, d, -, hd, hvd, -⟩
    exact ⟨d, (vtx_eq_iff M x d).mp hvd.symm, hd⟩
  · rintro ⟨y, hxy, hyt⟩
    refine ⟨dartHeadVertex M y, ?_⟩
    have := step_of_tail hm hyt
    rwa [← (vtx_eq_iff M x y).mpr hxy] at this

theorem notSource_iff (hm : ∀ d, ¬ M.missing d) (x : D) :
    ¬ IsSrc M (dartTailVertex M x) ↔
      ∃ y, M.toCombinatorialMap.rot.SameCycle x y ∧ ¬ M.tail y := by
  unfold IsSrc
  rw [not_not]
  constructor
  · rintro ⟨u, d, -, hd, -, hvd⟩
    exact ⟨M.toCombinatorialMap.edgeInv d, (vtx_eq_iff M x _).mp hvd.symm,
      fun h => (tail_edgeInv hm d).mp h hd⟩
  · rintro ⟨y, hxy, hyt⟩
    have ht : M.tail (M.toCombinatorialMap.edgeInv y) := (tail_edgeInv hm y).mpr hyt
    refine ⟨dartTailVertex M (M.toCombinatorialMap.edgeInv y), ?_⟩
    have := step_of_tail hm ht
    rwa [head_edgeInv, ← (vtx_eq_iff M x y).mpr hxy] at this

theorem not_source_and_sink (hm : ∀ d, ¬ M.missing d) (v : MapVertex M) :
    ¬ (IsSrc M v ∧ IsSnk M v) := by
  induction v using Quotient.inductionOn with
  | h d =>
    rintro ⟨hs, hk⟩
    by_cases ht : M.tail d
    · exact (notSink_iff hm d).mpr ⟨d, Equiv.Perm.SameCycle.refl _ _, ht⟩ hk
    · exact (notSource_iff hm d).mpr ⟨d, Equiv.Perm.SameCycle.refl _ _, ht⟩ hs

theorem source_all_tail (hm : ∀ d, ¬ M.missing d) {x : D}
    (hs : IsSrc M (dartTailVertex M x)) {y : D}
    (hxy : M.toCombinatorialMap.rot.SameCycle x y) : M.tail y := by
  by_contra h
  exact (notSource_iff hm x).mpr ⟨y, hxy, h⟩ hs

theorem sink_no_tail (hm : ∀ d, ¬ M.missing d) {x : D}
    (hs : IsSnk M (dartTailVertex M x)) {y : D}
    (hxy : M.toCombinatorialMap.rot.SameCycle x y) : ¬ M.tail y :=
  fun h => (notSink_iff hm x).mpr ⟨y, hxy, h⟩ hs

theorem vertex_changes_pole (hm : ∀ d, ¬ M.missing d) {x : D}
    (hp : IsSrc M (dartTailVertex M x) ∨ IsSnk M (dartTailVertex M x)) :
    changes M.toCombinatorialMap.rot⁻¹ M.tail x = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  rw [mem_changes, Equiv.Perm.sameCycle_inv] at hy
  obtain ⟨hxy, hiff⟩ := hy
  have hxy' : M.toCombinatorialMap.rot.SameCycle x (M.toCombinatorialMap.rot⁻¹ y) :=
    hxy.trans ⟨-1, by simp⟩
  rcases hp with hs | hk
  · exact hiff.mp (source_all_tail hm hs hxy) (source_all_tail hm hs hxy')
  · exact sink_no_tail hm hk hxy (hiff.mpr (sink_no_tail hm hk hxy'))

theorem vertex_changes_ge (hm : ∀ d, ¬ M.missing d) {x : D}
    (hns : ¬ IsSrc M (dartTailVertex M x)) (hnk : ¬ IsSnk M (dartTailVertex M x)) :
    2 ≤ (changes M.toCombinatorialMap.rot⁻¹ M.tail x).card := by
  obtain ⟨y1, h1, h1t⟩ := (notSink_iff hm x).mp hnk
  obtain ⟨y2, h2, h2t⟩ := (notSource_iff hm x).mp hns
  have hc : (M.toCombinatorialMap.rot⁻¹).SameCycle y1 y2 := by
    rw [Equiv.Perm.sameCycle_inv]; exact h1.symm.trans h2
  rw [changes_eq_of_sameCycle (b := M.tail) (π := M.toCombinatorialMap.rot⁻¹)
    (x' := y1) (by rw [Equiv.Perm.sameCycle_inv]; exact h1)]
  exact two_le_card_changes h1t h2t hc

theorem all_eq_two {ι : Type*} (S : Finset ι) (c : ι → ℕ) (h : ∀ q ∈ S, 2 ≤ c q)
    (hs : ∑ q ∈ S, c q ≤ 2 * S.card) : ∀ q ∈ S, c q = 2 := by
  intro q hq
  by_contra hne
  have hlt : ∑ _q ∈ S, 2 < ∑ q ∈ S, c q :=
    Finset.sum_lt_sum h ⟨q, hq, by have := h q hq; omega⟩
  rw [Finset.sum_const, smul_eq_mul] at hlt
  omega

/-- The double count: every face has exactly two extremal corners and every non-pole vertex exactly
two switch corners. -/
theorem card_changes (hB : FSHyp M) :
    (∀ x, (changes M.toCombinatorialMap.faceSucc M.tail x).card = 2) ∧
    (∀ x, ¬ IsSrc M (dartTailVertex M x) → ¬ IsSnk M (dartTailVertex M x) →
      (changes M.toCombinatorialMap.rot⁻¹ M.tail x).card = 2) := by
  classical
  have hm := hB.noMissing
  set φ := M.toCombinatorialMap.faceSucc with hφ
  set ρ := M.toCombinatorialMap.rot⁻¹ with hρ
  set α := M.toCombinatorialMap.edgeInv with hα
  -- the two finsets of corners
  set Ext : Finset (D) := Finset.univ.filter (fun d => M.tail d ↔ ¬ M.tail (φ d)) with hExt
  set Sw : Finset (D) := Finset.univ.filter (fun d => M.tail d ↔ ¬ M.tail (ρ d)) with hSw
  have hExtSw : Ext.card + Sw.card = Fintype.card D := by
    have h1 : Ext.card = Swᶜ.card := by
      refine Finset.card_bij (fun e _ => α e) ?_ ?_ ?_
      · intro e he
        simp only [hExt, hSw, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl] at he ⊢
        have := tail_edgeInv hm e
        rw [phi_apply] at he
        tauto
      · intro a _ b _ hab; exact M.toCombinatorialMap.edgeInv.injective hab
      · intro x hx
        refine ⟨α x, ?_, M.toCombinatorialMap.edgeInv_invol x⟩
        simp only [hExt, hSw, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl] at hx ⊢
        have := tail_edgeInv hm (α x)
        rw [M.toCombinatorialMap.edgeInv_invol] at this
        rw [phi_apply, M.toCombinatorialMap.edgeInv_invol]
        tauto
    rw [h1, Finset.card_compl]
    have : Sw.card ≤ Fintype.card D := Finset.card_le_univ _
    omega
  -- Euler
  have hEuler := hB.planar.2
  have h2E : 2 * M.toCombinatorialMap.numEdges = Fintype.card D :=
    M.toCombinatorialMap.two_mul_numEdges
  have hFcard : M.toCombinatorialMap.numFaces =
      Fintype.card (CombinatorialMap.FaceQuotient M.toCombinatorialMap) := by
    unfold CombinatorialMap.numFaces; convert rfl
  have hVcard : M.toCombinatorialMap.numVertices = Fintype.card (MapVertex M) := by
    unfold CombinatorialMap.numVertices; convert rfl
  unfold CombinatorialMap.eulerChar at hEuler
  -- face sums
  have hfaceSum : Ext.card = ∑ q : CombinatorialMap.FaceQuotient M.toCombinatorialMap,
      (Ext.filter (fun d => (Quotient.mk _ d : CombinatorialMap.FaceQuotient M.toCombinatorialMap)
        = q)).card :=
    card_changes_eq_sum φ M.tail _
  have hfq : ∀ x y : D, (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x :
      CombinatorialMap.FaceQuotient M.toCombinatorialMap) = Quotient.mk _ y ↔ φ.SameCycle x y :=
    fun x y => Quotient.eq (r := Equiv.Perm.SameCycle.setoid φ)
  have hfterm : ∀ q : CombinatorialMap.FaceQuotient M.toCombinatorialMap, ∃ x : D,
      (Ext.filter (fun d => (Quotient.mk _ d : CombinatorialMap.FaceQuotient M.toCombinatorialMap)
        = q)).card = (changes φ M.tail x).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨x, ?_⟩
      convert congrArg Finset.card (fiber_eq_changes φ M.tail (fun d =>
        (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d :
        CombinatorialMap.FaceQuotient M.toCombinatorialMap)) hfq x)
  have hfge : ∀ q : CombinatorialMap.FaceQuotient M.toCombinatorialMap,
      2 ≤ (Ext.filter (fun d => (Quotient.mk _ d : CombinatorialMap.FaceQuotient
        M.toCombinatorialMap) = q)).card := by
    intro q
    obtain ⟨x, hx⟩ := hfterm q
    rw [hx]
    obtain ⟨p, q', hp, hq', hpt, hqt⟩ := face_nonconst hB.acyclic hm x
    rw [changes_eq_of_sameCycle hp]
    exact two_le_card_changes hpt hqt (hp.symm.trans hq')
  have hExtGe : 2 * Fintype.card (CombinatorialMap.FaceQuotient M.toCombinatorialMap) ≤ Ext.card := by
    rw [hfaceSum]
    have := Finset.card_nsmul_le_sum Finset.univ _ 2 (fun q _ => hfge q)
    simpa [mul_comm] using this
  -- vertex sums
  obtain ⟨s, hs, hsu⟩ := hB.exists_source
  obtain ⟨t, ht, htu⟩ := hB.exists_sink
  have hst : s ≠ t := fun h => not_source_and_sink hm s ⟨hs, h ▸ ht⟩
  set S : Finset (MapVertex M) := Finset.univ \ {s, t} with hS
  have hScard : S.card + 2 = Fintype.card (MapVertex M) := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({s, t} : Finset (MapVertex M)))
    rw [Finset.card_pair hst] at this
    rw [hS]; exact this
  have hvq : ∀ x y : D, (Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot) x :
      MapVertex M) = Quotient.mk _ y ↔ ρ.SameCycle x y := by
    intro x y
    rw [hρ, Equiv.Perm.sameCycle_inv]
    exact Quotient.eq (r := Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot)
  have hvertSum : Sw.card = ∑ q : MapVertex M,
      (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card :=
    card_changes_eq_sum ρ M.tail _
  have hvterm : ∀ q : MapVertex M, ∃ x : D, (Quotient.mk _ x : MapVertex M) = q ∧
      (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card =
        (changes ρ M.tail x).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨x, rfl, ?_⟩
      convert congrArg Finset.card (fiber_eq_changes ρ M.tail (fun d => (Quotient.mk
        (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot) d : MapVertex M)) hvq x)
  have hvge : ∀ q ∈ S, 2 ≤ (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card := by
    intro q hq
    obtain ⟨x, hxq, hx⟩ := hvterm q
    rw [hx]
    simp only [hS, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hq
    have hq1 : ¬ IsSrc M q := fun h => hq.1 (hsu q h)
    have hq2 : ¬ IsSnk M q := fun h => hq.2 (htu q h)
    subst hxq
    exact vertex_changes_ge hm hq1 hq2
  have hSwGe : 2 * S.card ≤ Sw.card := by
    rw [hvertSum]
    calc 2 * S.card = ∑ _q ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ q ∈ S, (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card :=
          Finset.sum_le_sum hvge
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  -- arithmetic
  have hExtEq : Ext.card = 2 * Fintype.card (CombinatorialMap.FaceQuotient M.toCombinatorialMap) := by
    omega
  have hSwEq : Sw.card = 2 * S.card := by
    omega
  constructor
  · intro x
    have hall := all_eq_two (Finset.univ : Finset (CombinatorialMap.FaceQuotient
      M.toCombinatorialMap)) (fun q => (Ext.filter (fun d => (Quotient.mk _ d :
        CombinatorialMap.FaceQuotient M.toCombinatorialMap) = q)).card)
      (fun q _ => hfge q) (by
        rw [← hfaceSum, hExtEq]; simp [mul_comm])
    have := hall (Quotient.mk _ x) (Finset.mem_univ _)
    have e := congrArg Finset.card (fiber_eq_changes φ M.tail (fun d =>
        (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d :
        CombinatorialMap.FaceQuotient M.toCombinatorialMap)) hfq x)
    rw [← e]
    convert this
  · intro x hns hnk
    have hsub : ∑ q ∈ S, (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card ≤
        Sw.card := by
      rw [hvertSum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hall := all_eq_two S
      (fun q => (Sw.filter (fun d => (Quotient.mk _ d : MapVertex M) = q)).card) hvge
      (hsub.trans hSwEq.le)
    have hxS : (Quotient.mk _ x : MapVertex M) ∈ S := by
      simp only [hS, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨fun h => hns (by
        have h' : dartTailVertex M x = s := h
        rw [h']; exact hs), fun h => hnk (by
        have h' : dartTailVertex M x = t := h
        rw [h']; exact ht)⟩
    have := hall _ hxS
    have e := congrArg Finset.card (fiber_eq_changes ρ M.tail (fun d => (Quotient.mk
        (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot) d : MapVertex M)) hvq x)
    rw [← e]
    convert this

/-- FS (ii): every face cycle is one forward run followed by one backward run. -/
theorem face_shape (hB : FSHyp M) (x : D) :
    ∃ y a c, M.toCombinatorialMap.faceSucc.SameCycle x y ∧
      Shape M.toCombinatorialMap.faceSucc M.tail y a c := by
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := face_nonconst hB.acyclic hB.noMissing x
  have h2 := (card_changes hB).1 p
  obtain ⟨y, a, c, hy, hsh⟩ := exists_shape hpt hqt (hp.symm.trans hq) h2.le
  exact ⟨y, a, c, hp.trans hy, hsh⟩

/-- FS (i): around a non-pole vertex the darts form one out-block followed by one in-block
(in the order of `rot⁻¹`); equivalently there are exactly two switch corners. -/
theorem vertex_shape (hB : FSHyp M) (x : D) (hns : ¬ IsSrc M (dartTailVertex M x))
    (hnk : ¬ IsSnk M (dartTailVertex M x)) :
    ∃ y a c, M.toCombinatorialMap.rot.SameCycle x y ∧
      Shape M.toCombinatorialMap.rot⁻¹ M.tail y a c := by
  have hm := hB.noMissing
  obtain ⟨y1, h1, h1t⟩ := (notSink_iff hm x).mp hnk
  obtain ⟨y2, h2, h2t⟩ := (notSource_iff hm x).mp hns
  have hc : (M.toCombinatorialMap.rot⁻¹).SameCycle y1 y2 := by
    rw [Equiv.Perm.sameCycle_inv]; exact h1.symm.trans h2
  have hx1 : (M.toCombinatorialMap.rot⁻¹).SameCycle x y1 := by
    rw [Equiv.Perm.sameCycle_inv]; exact h1
  have hcard := (card_changes hB).2 x hns hnk
  rw [changes_eq_of_sameCycle (b := M.tail) hx1] at hcard
  obtain ⟨y, a, c, hy, hsh⟩ := exists_shape h1t h2t hc hcard.le
  refine ⟨y, a, c, ?_, hsh⟩
  rw [← Equiv.Perm.sameCycle_inv]
  exact hx1.trans hy

/-- FS (iii), first half: poles have no switch corners. -/
theorem pole_no_switch (hB : FSHyp M) (x : D)
    (hp : IsSrc M (dartTailVertex M x) ∨ IsSnk M (dartTailVertex M x)) :
    changes M.toCombinatorialMap.rot⁻¹ M.tail x = ∅ :=
  vertex_changes_pole hB.noMissing hp

/-- Corollary used by `peel` (2): if a forward dart `o` has non-forward rotation neighbours on both
sides, it is the only forward dart at its vertex (that vertex has out-degree one). -/
theorem unique_out_of_isolated (hB : FSHyp M) {o : D} (ho : M.tail o)
    (hn : ¬ M.tail (M.toCombinatorialMap.rot⁻¹ o)) (hp : ¬ M.tail (M.toCombinatorialMap.rot o))
    {o' : D} (hoo' : M.toCombinatorialMap.rot.SameCycle o o') (ho' : M.tail o') : o' = o := by
  have hm := hB.noMissing
  have hnk : ¬ IsSnk M (dartTailVertex M o) :=
    (notSink_iff hm o).mpr ⟨o, Equiv.Perm.SameCycle.refl _ _, ho⟩
  have hns : ¬ IsSrc M (dartTailVertex M o) :=
    (notSource_iff hm o).mpr ⟨_, ⟨1, rfl⟩, hp⟩
  obtain ⟨y, a, c, hy, hsh⟩ := vertex_shape hB o hns hnk
  have hρ : ∀ z, M.toCombinatorialMap.rot.SameCycle o z → M.toCombinatorialMap.rot⁻¹.SameCycle y z := by
    intro z hz
    rw [Equiv.Perm.sameCycle_inv]; exact hy.symm.trans hz
  refine hsh.eq_of_isolated (hρ o (Equiv.Perm.SameCycle.refl _ _)) ho hn (by simpa using hp)
    (hρ o' hoo') ho'

/-- Face type from the run shape: a face with a forward run of length `a` and a backward run of
length `c` has `faceType = (c, a)` (backward darts first, as in the frozen `faceType`). -/
theorem faceType_eq_of_shape {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (hm : ∀ d, ¬ M.missing d) {y d : Fin N} {a c : ℕ}
    (hsh : Shape M.toCombinatorialMap.faceSucc M.tail y a c)
    (hyd : M.toCombinatorialMap.faceSucc.SameCycle y d) : faceType M hm d = (c, a) := by
  have e : ∀ P : Fin N → Prop, Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ P e} =
      Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle y e ∧ P e} := fun P =>
    Nat.card_congr (Equiv.subtypeEquivRight (fun e => and_congr_left'
      ⟨fun h => hyd.trans h, fun h => hyd.symm.trans h⟩))
  unfold faceType
  rw [e (fun e => ¬ M.tail e), e (fun e => M.tail e), hsh.natCard_false, hsh.natCard_true]

/-- Every face has a decomposition into a forward run of length `a ≥ 1` and a backward run of length
`c ≥ 1`, and its frozen `faceType` is `(c, a)`. -/
theorem face_type_shape {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hB : IsBipolar M)
    (d : Fin N) :
    ∃ y a c, M.toCombinatorialMap.faceSucc.SameCycle d y ∧
      Shape M.toCombinatorialMap.faceSucc M.tail y a c ∧ 0 < a ∧ 0 < c ∧
      faceType M hB.noMissing d = (c, a) := by
  obtain ⟨y, a, c, hy, hsh⟩ := face_shape (FSHyp.ofBipolar hB) d
  exact ⟨y, a, c, hy, hsh, hsh.1, hsh.2.1, faceType_eq_of_shape hB.noMissing hsh hy.symm⟩

theorem outer_iff_sameCycle {y : D} (hy : M.IsOuter y) (e : D) :
    M.IsOuter e ↔ M.toCombinatorialMap.faceSucc.SameCycle y e :=
  ⟨fun h => hy.symm.trans h, fun h => hy.trans h⟩

/-- FS (iii): for the external face the forward run starts at the source and ends at the sink (the
backward run then goes from the sink back to the source).  Generic dart type; the poles are assumed
to lie on the external face. -/
theorem outer_shape_gen (hB : FSHyp M) {s t : MapVertex M} (hs : IsSrc M s) (ht : IsSnk M t)
    (hso : ∃ z, M.IsOuter z ∧ dartTailVertex M z = s)
    (hto : ∃ z, M.IsOuter z ∧ dartTailVertex M z = t) :
    ∃ y a c, M.IsOuter y ∧ Shape M.toCombinatorialMap.faceSucc M.tail y a c ∧
      dartTailVertex M y = s ∧
      dartHeadVertex M ((M.toCombinatorialMap.faceSucc)^[a - 1] y) = t := by
  have hm := hB.noMissing
  set φ := M.toCombinatorialMap.faceSucc with hφ
  obtain ⟨y0, a, c, hy0, hsh⟩ := face_shape hB M.outer
  have hout : M.IsOuter y0 := hy0
  have hall : ∀ e, M.IsOuter e ↔ φ.SameCycle y0 e := outer_iff_sameCycle hout
  -- the source
  obtain ⟨z, hz, hzv⟩ := hso
  have hzs : IsSrc M (dartTailVertex M z) := by rw [hzv]; exact hs
  have hztail : M.tail z := source_all_tail hm hzs (Equiv.Perm.SameCycle.refl _ _)
  have hwz : φ (φ.symm z) = z := φ.apply_symm_apply z
  have hwv : dartTailVertex M (M.toCombinatorialMap.edgeInv (φ.symm z)) = dartTailVertex M z := by
    have := vtx_rot_inv M (M.toCombinatorialMap.edgeInv (φ.symm z))
    rw [← phi_apply, hwz] at this
    exact this.symm
  have hwtail : ¬ M.tail (φ.symm z) := by
    intro h
    have h1 : M.tail (M.toCombinatorialMap.edgeInv (φ.symm z)) := by
      have := source_all_tail hm hzs (y := M.toCombinatorialMap.edgeInv (φ.symm z))
        ((vtx_eq_iff M z _).mp hwv.symm)
      exact this
    exact (tail_edgeInv hm _).mp h1 h
  have hwc : φ.SameCycle y0 (φ.symm z) :=
    ((hall z).mp hz).trans ⟨-1, by simp⟩
  have hyz : φ (φ.symm z) = y0 :=
    hsh.ft_eq hwc ⟨hwtail, by rw [hwz]; exact hztail⟩
  have hy0z : y0 = z := by rw [← hyz, hwz]
  -- the sink
  obtain ⟨z', hz', hzv'⟩ := hto
  have hzs' : IsSnk M (dartTailVertex M z') := by rw [hzv']; exact ht
  have hztail' : ¬ M.tail z' := sink_no_tail hm hzs' (Equiv.Perm.SameCycle.refl _ _)
  have hwz' : φ (φ.symm z') = z' := φ.apply_symm_apply z'
  have hwv' : dartTailVertex M (M.toCombinatorialMap.edgeInv (φ.symm z')) = dartTailVertex M z' := by
    have := vtx_rot_inv M (M.toCombinatorialMap.edgeInv (φ.symm z'))
    rw [← phi_apply, hwz'] at this
    exact this.symm
  have hwtail' : M.tail (φ.symm z') := by
    by_contra h
    have h1 : ¬ M.tail (M.toCombinatorialMap.edgeInv (φ.symm z')) :=
      sink_no_tail hm hzs' ((vtx_eq_iff M z' _).mp hwv'.symm)
    exact h1 ((tail_edgeInv hm _).mpr h)
  have hwc' : φ.SameCycle y0 (φ.symm z') :=
    ((hall z').mp hz').trans ⟨-1, by simp⟩
  have htf := hsh.tf_eq hwc' ⟨hwtail', by rw [hwz']; exact hztail'⟩
  have hhead : dartHeadVertex M (φ^[a - 1] y0) = t := by
    rw [← htf, ← vtx_phi, hwz', hzv']
  refine ⟨y0, a, c, hout, hsh, ?_, hhead⟩
  rw [hy0z]; exact hzv

/-- FS (iii) for `IsBipolar`: the forward run of the external cycle starts at the source and ends at
the sink; its length is `leftLen M` and the backward run has length `rightLen M`. -/
theorem outer_shape {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hB : IsBipolar M)
    {s t : MapVertex M} (hs : IsSourceV M s) (ht : IsSinkV M t) :
    ∃ y a c, M.IsOuter y ∧ Shape M.toCombinatorialMap.faceSucc M.tail y a c ∧
      dartTailVertex M y = s ∧
      dartHeadVertex M ((M.toCombinatorialMap.faceSucc)^[a - 1] y) = t ∧
      a = leftLen M ∧ c = rightLen M := by
  have hm := hB.noMissing
  set φ := M.toCombinatorialMap.faceSucc with hφ
  obtain ⟨y0, a, c, hout, hsh, hys, hyt⟩ := outer_shape_gen (FSHyp.ofBipolar hB) hs ht
    (hB.source_outer s hs |> fun ⟨d, h1, h2⟩ => ⟨d, h1, h2⟩)
    (hB.sink_outer t ht |> fun ⟨d, h1, h2⟩ => ⟨d, h1, h2⟩)
  have hall : ∀ e, M.IsOuter e ↔ φ.SameCycle y0 e := outer_iff_sameCycle hout
  have hleft : a = leftLen M := by
    unfold leftLen
    rw [← hsh.natCard_true]
    exact (Nat.card_congr (Equiv.subtypeEquivRight (fun e => by
      rw [hall e]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hm e, h3⟩⟩))).symm
  have hright : c = rightLen M := by
    unfold rightLen
    rw [← hsh.natCard_false]
    exact (Nat.card_congr (Equiv.subtypeEquivRight (fun e => by
      rw [hall e]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hm e, h3⟩⟩))).symm
  exact ⟨y0, a, c, hout, hsh, hys, hyt, hleft, hright⟩

end FaceShape

end BipolarBusemann
