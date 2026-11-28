module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawAlg

/-!
# The law of `Ẑ` (packet B4, BR1): the cylinders of `Ẑ` have the quadrant-law masses

`zl_prob_ZEv`: for every word `w`, `ZlZEv w` is measurable and `P (ZlZEv w) = ZlQL W w = ν(w) U(l_n) 1{l ≥ 0}`, by strong
induction on the length of `w`: the first piece of `Ẑ` is the walk up to its first jump below `0`, which is
replaced by the forced east step at time `N^R_1 - 1`; the remainder is `Ẑ` of the shifted sequence, independent of
the first piece by the strong Markov property (`zl_prob_Dev`), and `zl_qsum_eq` is the B-comb identity.

`zl_br1_isQuadrantLaw` is the statement `(W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)))` satisfies the frozen `IsQuadrantLaw W 0`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant MeasureTheory
open BipolarBusemann.Internal.Walk (Lstep Rstep)
open scoped ENNReal NNReal

theorem zl_depsBelow_D0 (w : List Step) : DepsBelow w.length (ZlD0 w) := by
  have key : ∀ ζ ζ' : ℕ → Step, (∀ i < w.length, ζ i = ζ' i) → ζ ∈ ZlD0 w → ζ' ∈ ZlD0 w := by
    rintro ζ ζ' h ⟨hc, hj⟩
    refine ⟨fun i hi => ?_, fun j hj' => ?_⟩
    · rw [← h i hi]; exact hc i hi
    · have := hj j hj'
      simp only [Lw1] at this ⊢
      rw [← ZlZwalkN_congr h hj']; exact this
  intro ζ ζ' h
  exact ⟨key ζ ζ' h, key ζ' ζ (fun i hi => (h i hi).symm)⟩

theorem zl_measurableSet_D0 (w : List Step) : MeasurableSet (ZlD0 w) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  exact (zl_depsBelow_D0 w).measurableSet

theorem zl_zev_eq_set (w : List Step) :
    ZlZEv w = {ζ | ZlGoodSeq ζ} ∩ (ZlD0 w ∪ ⋃ a ∈ Finset.range w.length, ZlDev w a) := by
  ext ζ
  by_cases hG : ZlGoodSeq ζ
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hG, true_and, Set.mem_union, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    have := zl_zev_iff w hG
    simpa [Finset.mem_range] using this
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hG, false_and, iff_false]
    intro h; exact hG h.1

theorem zl_disjoint_Dev (w : List Step) {a a' : ℕ} (h : a ≠ a') : Disjoint (ZlDev w a) (ZlDev w a') := by
  refine Set.disjoint_left.2 fun ζ h1 h2 => h ?_
  have e1 : descTime ζ 0 = some (a + 1) := h1.1.1.2.1
  have e2 : descTime ζ 0 = some (a' + 1) := h2.1.1.2.1
  rw [e1] at e2
  have := Option.some.inj e2
  omega

theorem zl_disjoint_D0_Dev (w : List Step) {a : ℕ} (ha : a < w.length) : Disjoint (ZlD0 w) (ZlDev w a) := by
  refine Set.disjoint_left.2 fun ζ h1 h2 => ?_
  have e1 : descTime ζ 0 = some (a + 1) := h2.1.1.2.1
  obtain ⟨d1, d2, d3⟩ := BipolarBusemann.Internal.Walk.descTime_spec e1
  have := h1.2 (a + 1) (by omega)
  have d2' : Lw1 ζ (a + 1) < Lw1 ζ 0 := d2
  rw [ZlLw1_zero] at d2'
  omega

theorem zl_prob_ZEv_step (W : Weights) (w : List Step)
    (hm : ∀ a ∈ Finset.range w.length, MeasurableSet (ZlZEv (w.drop (a + 1)))) :
    MeasurableSet (ZlZEv w) ∧ W.lawN (ZlZEv w) = W.lawN (ZlD0 w) +
      ∑ a ∈ Finset.range w.length, W.lawN (ZlAev w a) * W.lawN (ZlZEv (w.drop (a + 1))) := by
  have hDev : ∀ a ∈ Finset.range w.length, MeasurableSet (ZlDev w a) :=
    fun a ha => zl_measurableSet_Dev w a (hm a ha)
  have hU : MeasurableSet (⋃ a ∈ Finset.range w.length, ZlDev w a) :=
    Finset.measurableSet_biUnion _ hDev
  rw [zl_zev_eq_set]
  refine ⟨zl_measurableSet_goodSeq.inter ((zl_measurableSet_D0 w).union hU), ?_⟩
  have hnull : W.lawN ((ZlD0 w ∪ ⋃ a ∈ Finset.range w.length, ZlDev w a) \ {ζ | ZlGoodSeq ζ}) = 0 :=
    measure_mono_null (fun ζ hζ => hζ.2) (ae_iff.1 (zl_ae_goodSeq W))
  rw [Set.inter_comm, measure_inter_conull' hnull]
  have hd : Disjoint (ZlD0 w) (⋃ a ∈ Finset.range w.length, ZlDev w a) := by
    rw [Set.disjoint_iUnion₂_right]
    exact fun a ha => zl_disjoint_D0_Dev w (Finset.mem_range.1 ha)
  rw [measure_union hd hU, measure_biUnion_finset _ hDev]
  · refine congrArg _ (Finset.sum_congr rfl fun a ha => zl_prob_Dev W w a (hm a ha))
  · intro a _ a' _ h
    exact zl_disjoint_Dev w h

theorem zl_prob_ZEv (W : Weights) : ∀ (n : ℕ) (w : List Step), w.length = n →
    MeasurableSet (ZlZEv w) ∧ W.lawN (ZlZEv w) = ZlQL W w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    have hIH : ∀ a ∈ Finset.range w.length,
        MeasurableSet (ZlZEv (w.drop (a + 1))) ∧ W.lawN (ZlZEv (w.drop (a + 1))) = ZlQL W (w.drop (a + 1)) :=
      fun a ha => ih _ (by simp at ha ⊢; omega) _ rfl
    obtain ⟨hm, hp⟩ := zl_prob_ZEv_step W w (fun a ha => (hIH a ha).1)
    refine ⟨hm, ?_⟩
    rw [hp]
    exact zl_qsum_eq W w fun a ha => (hIH a ha).2

theorem zl_depsBelow_cylL (w : List Step) : DepsBelow w.length (zl_cylL w) := by
  have key : ∀ ζ ζ' : ℕ → Step, (∀ i < w.length, ζ i = ζ' i) → ζ ∈ zl_cylL w → ζ' ∈ zl_cylL w := by
    intro ζ ζ' h hz i hi
    rw [← h i hi]; exact hz i hi
  intro ζ ζ' h
  exact ⟨key ζ ζ' h, key ζ' ζ (fun i hi => (h i hi).symm)⟩

theorem zl_measurableSet_cylL (w : List Step) : MeasurableSet (zl_cylL w) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  exact (zl_depsBelow_cylL w).measurableSet

theorem zl_measurableSet_good_zhat_eq (W : Weights) (n : ℕ) (s : Step) :
    MeasurableSet {ζ : ℕ → Step | ZlGoodSeq ζ ∧ Zhat ζ n = s} := by
  have : {ζ : ℕ → Step | ZlGoodSeq ζ ∧ Zhat ζ n = s} =
      ⋃ w : List Step, (ZlZEv w ∩ {_ζ | w.length = n + 1 ∧ w[n]? = some s}) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hG, hz⟩
      refine ⟨(List.range (n + 1)).map (Zhat ζ), ⟨hG, fun i hi => by simp⟩, by simp, ?_⟩
      simp [hz]
    · rintro ⟨w, ⟨hG, hz⟩, hl, hw⟩
      refine ⟨hG, ?_⟩
      have hn : n < w.length := by omega
      rw [hz n hn]
      rw [List.getElem?_eq_getElem hn] at hw
      exact Option.some.inj hw
  rw [this]
  exact MeasurableSet.iUnion fun w => (zl_prob_ZEv W _ w rfl).1.inter (MeasurableSet.const _)

open Classical in
/-- `Ẑ` made total: junk on bad sequences. -/
noncomputable def ZlZhatT (ζ : ℕ → Step) : ℕ → Step := if ZlGoodSeq ζ then Zhat ζ else fun _ => Step.east

theorem zl_measurable_ZhatT (W : Weights) : Measurable ZlZhatT := by
  refine measurable_pi_iff.2 fun n => measurable_to_countable' fun s => ?_
  have : (fun ζ => ZlZhatT ζ n) ⁻¹' {s} =
      {ζ : ℕ → Step | ZlGoodSeq ζ ∧ Zhat ζ n = s} ∪ ({ζ | ZlGoodSeq ζ}ᶜ ∩ {_ζ | Step.east = s}) := by
    ext ζ
    by_cases hG : ZlGoodSeq ζ <;> simp [ZlZhatT, hG]
  rw [this]
  exact (zl_measurableSet_good_zhat_eq W n s).union (zl_measurableSet_goodSeq.compl.inter (MeasurableSet.const _))

theorem zl_measurable_shift0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) :=
  Measurable.of_eval fun i => measurable_pi_apply _

theorem zl_map_shift0 (W : Weights) : W.lawZ.map (fun ξ => shiftSeq ξ 0) = W.lawN := by
  have h := (BipolarBusemann.Internal.LocalLimit.Exhaust.measurePreserving_compInj W
    (fun i : ℕ => (i : ℤ) + 1) BipolarBusemann.Internal.LocalLimit.Exhaust.injective_fwd).map_eq
  have e : (fun ξ : ℤ → Step => shiftSeq ξ 0) = fun ξ (i : ℕ) => ξ ((i : ℤ) + 1) := by
    funext ξ i; simp [shiftSeq]
  rw [e]; exact h

theorem zl_aemeasurable_Zhat_shift (W : Weights) :
    AEMeasurable (fun ξ => Zhat (shiftSeq ξ 0)) W.lawZ := by
  refine ((zl_measurable_ZhatT W).comp zl_measurable_shift0).aemeasurable.congr ?_
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO
  have hG : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hO, hR_of_oscZ hO⟩
  simp [ZlZhatT, hG]

theorem ZlU_zero_eq_one (W : Weights) : W.U (((0 : ℕ) : ℝ≥0)) = 1 := by
  haveI := BipolarBusemann.Internal.Walk.instSkipFreeStepLawNuMap W
  rw [BipolarBusemann.Internal.Walk.U_natCast, Fluct.renewalU_zero]
  simp

/-- **BR1.** The law of `Ẑ (shiftSeq ξ 0)` under `W.lawZ` is the quadrant law started at `0`: the cylinders of
`Ẑ` have the prefix masses `ν(w) U(l_n)/U(0) 1{l ≥ 0}` of Definition 3.1 ((3.3)-(3.4)). -/
theorem zl_br1_isQuadrantLaw (W : Weights) :
    IsQuadrantLaw W 0 (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) := by
  intro w
  have hcyl : MeasurableSet {ζ : ℕ → Step | ∀ i (h : i < w.length), ζ i = w[i]} := zl_measurableSet_cylL w
  rw [Measure.map_apply_of_aemeasurable (zl_aemeasurable_Zhat_shift W) hcyl]
  have h1 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' {ζ : ℕ → Step | ∀ i (h : i < w.length), ζ i = w[i]}) =
      W.lawZ ((fun ξ => shiftSeq ξ 0) ⁻¹' ZlZEv w) := by
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO
    have hG : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hO, hR_of_oscZ hO⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ZlZEv, hG, true_and]
  rw [h1, ← Measure.map_apply zl_measurable_shift0 (zl_prob_ZEv W _ w rfl).1, zl_map_shift0,
    (zl_prob_ZEv W _ w rfl).2, ZlQL, zl_wprod, ZlU_zero_eq_one]
  simp only [Nat.cast_zero, zero_add, div_one]
  by_cases h : ZlNN w
  · have h' : ∀ j ≤ w.length, 0 ≤ (partSum w j).1 := h
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ j ≤ w.length, 0 ≤ (partSum w j).1 := h
    rw [if_neg h, if_neg h']

end BipolarBusemann.Internal.Section4

end
