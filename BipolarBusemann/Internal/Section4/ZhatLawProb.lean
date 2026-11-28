module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawMeas
public import BipolarBusemann.Internal.Section4.BComb
public import BipolarBusemann.Internal.Walk.QuadrantLaw

/-!
# The law of `Ẑ` (packet B4): probabilities of the pieces

For `W : Weights`, `P = W.lawN`: `P (zl_cylL w) = ∏ ν(w_i)`; `P (ZlD0 w)` is that product if all partial sums of the
first coordinate are nonnegative and `0` otherwise; the first piece ends at step `a` with probability
`ν(w|[0,a)) · P[a ≤ -(l_a + 1)]` (`zl_prob_Aev`), and by the strong Markov property at `N^R_1`
(`strongMarkov_inter`) `P (ZlDev w a) = P (ZlAev w a) · P (ZlZEv (w.drop (a+1)))` (`zl_prob_Dev`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Internal.Quadrant MeasureTheory
open BipolarBusemann.Internal.Walk (Lstep Rstep)
open scoped ENNReal NNReal

/-- The product `∏ ν(w_i)`. -/
noncomputable def zl_wprod (W : Weights) (w : List Step) : ℝ≥0∞ := (w.map fun s => W.nu {s}).prod

theorem zl_prob_cylL (W : Weights) (w : List Step) : W.lawN (zl_cylL w) = zl_wprod W w := by
  haveI : IsProbabilityMeasure W.nu := inferInstance
  have h1 : zl_cylL w = cyl w.length (fun j : ℕ => w.getD j Step.east) := by
    ext ζ
    simp only [zl_cylL, cyl, Set.mem_ofPred_eq]
    constructor
    · intro h i hi; rw [h i hi]; simp [List.getElem?_eq_getElem hi]
    · intro h i hi; rw [h i hi]; simp [List.getElem?_eq_getElem hi]
  rw [h1]
  show iidLaw W.nu _ = _
  rw [iidLaw_cyl, zl_wprod, BipolarBusemann.Internal.Walk.prod_nu_eq,
    ← Fin.prod_univ_eq_prod_range (fun i => W.nu {w.getD i Step.east}) w.length]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [BipolarBusemann.Internal.Walk.listWord, List.getD_eq_getElem _ _ i.2]

theorem zl_partSum_take' (w : List Step) {a j : ℕ} (h : j ≤ a) : partSum (w.take a) j = partSum w j := by
  unfold partSum
  rw [List.take_take, min_eq_left h]

open Classical in
theorem zl_prob_D0 (W : Weights) (w : List Step) :
    W.lawN (ZlD0 w) = if ZlNN w then zl_wprod W w else 0 := by
  split_ifs with h
  · rw [← zl_prob_cylL]
    congr 1
    ext ζ
    simp only [ZlD0, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hc => ⟨hc, fun j hj => ?_⟩⟩
    rw [ZlLw1_cylL hc hj]; exact h j hj
  · have : ZlD0 w = ∅ := by
      ext ζ
      simp only [ZlD0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc hj
      apply h
      intro j hj'
      rw [← ZlLw1_cylL hc hj']; exact hj j hj'
    rw [this]; simp

theorem zl_aev_iff {w : List Step} {a : ℕ} {ζ : ℕ → Step} (hζ : ζ ∈ zl_cylL (w.take a)) (ha : a ≤ w.length) :
    descTime ζ 0 = some (a + 1) ↔
      (∀ j ≤ a, 0 ≤ (partSum w j).1) ∧ Lstep (ζ a) < -(partSum w a).1 := by
  have hlen : (w.take a).length = a := by simp; omega
  have hL : ∀ j ≤ a, Lw1 ζ j = (partSum w j).1 := fun j hj => by
    rw [ZlLw1_cylL hζ (by omega), zl_partSum_take' w hj]
  have hstep : Lw1 ζ (a + 1) = Lw1 ζ a + Lstep (ζ a) := by
    simp [Lw1, ZwalkN_succ, Lstep]
  constructor
  · intro h
    obtain ⟨d1, d2, d3⟩ := BipolarBusemann.Internal.Walk.descTime_spec h
    have d2' : Lw1 ζ (a + 1) < Lw1 ζ 0 := d2
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simp [zl_partSum_zero']
      · have := d3 j hpos (by omega)
        have h' : Lw1 ζ 0 ≤ Lw1 ζ j := this
        rw [ZlLw1_zero, hL j hj] at h'; exact h'
    · rw [hstep, hL a le_rfl, ZlLw1_zero] at d2'; omega
  · rintro ⟨h1, h2⟩
    refine BipolarBusemann.Internal.Walk.descTime_eq_of_spec (by omega) ?_ fun j hj1 hj2 => ?_
    · show Lw1 ζ (a + 1) < Lw1 ζ 0
      rw [hstep, hL a le_rfl, ZlLw1_zero]; omega
    · show Lw1 ζ 0 ≤ Lw1 ζ j
      rw [ZlLw1_zero, hL j (by omega)]; exact h1 j (by omega)

theorem zl_depsBelow_cylL_take (w : List Step) (a : ℕ) : DepsBelow a (zl_cylL (w.take a)) := by
  intro ζ ζ' h
  have key : ∀ ζ ζ' : ℕ → Step, (∀ i < a, ζ i = ζ' i) → ζ ∈ zl_cylL (w.take a) → ζ' ∈ zl_cylL (w.take a) := by
    intro ζ ζ' h hz i hi
    have hi' : i < a := by simp at hi; omega
    rw [← h i hi']; exact hz i hi
  exact ⟨key ζ ζ' h, key ζ' ζ (fun i hi => (h i hi).symm)⟩

open Classical in
theorem zl_prob_Aev (W : Weights) (w : List Step) (a : ℕ) :
    W.lawN (ZlAev w a) = if (w[a]? = some Step.east ∧ ∀ j ≤ a, 0 ≤ (partSum w j).1) then
      zl_wprod W (w.take a) * W.nu {s | Lstep s < -(partSum w a).1} else 0 := by
  haveI : Nonempty Step := ⟨Step.east⟩
  by_cases hc : w[a]? = some Step.east ∧ ∀ j ≤ a, 0 ≤ (partSum w j).1
  · rw [if_pos hc]
    have ha : a < w.length := (List.getElem?_eq_some_iff.1 hc.1).1
    have hset : ZlAev w a = zl_cylL (w.take a) ∩
        shiftN a ⁻¹' {ζ : ℕ → Step | Lstep (ζ 0) < -(partSum w a).1} := by
      ext ζ
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, ((zl_aev_iff h1 ha.le).1 h2).2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (zl_aev_iff h1 ha.le).2 ⟨hc.2, h2⟩, hc.1⟩
    rw [hset]
    have hB : MeasurableSet {ζ : ℕ → Step | Lstep (ζ 0) < -(partSum w a).1} :=
      (MeasurableSpace.measurableSet_top : MeasurableSet {s : Step | Lstep s < -(partSum w a).1}).preimage
        (measurable_pi_apply 0)
    have := prob_inter_shiftN W.nu (zl_depsBelow_cylL_take w a) (zl_depsBelow_cylL_take w a).measurableSet
      Step.east hB
    show (Measure.infinitePi fun _ : ℕ => W.nu) _ = _
    rw [this]
    congr 1
    · exact zl_prob_cylL W (w.take a)
    · have := (measurePreserving_eval_infinitePi (fun _ : ℕ => W.nu) 0).measure_preimage
        (s := {s : Step | Lstep s < -(partSum w a).1}) MeasurableSpace.measurableSet_top.nullMeasurableSet
      exact this
  · rw [if_neg hc]
    have : ZlAev w a = ∅ := by
      ext ζ
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      apply hc
      have ha : a < w.length := (List.getElem?_eq_some_iff.1 h3).1
      exact ⟨h3, ((zl_aev_iff h1 ha.le).1 h2).1⟩
    rw [this]; simp

theorem zl_measurableSet_Aev (w : List Step) (a : ℕ) : MeasurableSet (ZlAev w a) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  have : ZlAev w a = zl_cylL (w.take a) ∩ {ζ | descTime ζ 0 = some (a + 1)} ∩ {_ζ | w[a]? = some Step.east} := by
    ext ζ; simp only [ZlAev, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [this]
  exact ((zl_depsBelow_cylL_take w a).measurableSet.inter
    (zl_depsBelow_descTime (a + 1) (a + 1) le_rfl).measurableSet).inter (MeasurableSet.const _)

theorem zl_measurableSet_stopShift {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    {A B : Set (ℕ → Step)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  have h1 : A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B} =
      ⋃ n : ℕ, (A ∩ {ω | τ ω = n}) ∩ shiftN n ⁻¹' B := by
    rw [inter_ne_top_eq_iUnion, Set.iUnion_inter]
    refine Set.iUnion_congr fun n => ?_
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hA', h⟩, hB'⟩
      rw [h] at hB'
      exact ⟨⟨hA', h⟩, by simpa using hB'⟩
    · rintro ⟨⟨hA', h⟩, hB'⟩
      refine ⟨⟨hA', h⟩, ?_⟩
      rw [h]; simpa using hB'
  rw [h1]
  exact MeasurableSet.iUnion fun n =>
    (hA.inter (hτ.measurableSet_eq n)).inter ((measurable_shiftN n) hB)

theorem zl_measurableSet_Dev (w : List Step) (a : ℕ) (hB : MeasurableSet (ZlZEv (w.drop (a + 1)))) :
    MeasurableSet (ZlDev w a) :=
  zl_measurableSet_stopShift zl_isCoordStoppingTime_tauR1 (zl_measurableSet_Aev w a) hB

theorem zl_depsBelow_Aev_tau (w : List Step) (a n : ℕ) :
    DepsBelow n (ZlAev w a ∩ {ω | zl_tauR1 ω = n}) := by
  have key : ∀ ζ ζ' : ℕ → Step, (∀ i < n, ζ i = ζ' i) →
      ζ ∈ ZlAev w a ∩ {ω | zl_tauR1 ω = n} → ζ' ∈ ZlAev w a ∩ {ω | zl_tauR1 ω = n} := by
    rintro ζ ζ' h ⟨⟨hc, hd, he⟩, ht⟩
    have hp : ZlNR1Pred ζ n := (zl_tauR1_eq_iff ζ n).1 ht
    obtain ⟨t, ht', htn, -⟩ := hp
    have htt : t = a + 1 := by rw [hd] at ht'; exact (Option.some.inj ht').symm
    refine ⟨⟨fun i hi => ?_, zl_descTime_congr h hd (by omega), he⟩, ?_⟩
    · have hi' : i < a := by simp at hi; omega
      rw [← h i (by omega)]; exact hc i hi
    · exact (zl_tauR1_eq_iff ζ' n).2 (ZlNR1Pred.congr h ((zl_tauR1_eq_iff ζ n).1 ht))
  intro ζ ζ' h
  exact ⟨key ζ ζ' h, key ζ' ζ (fun i hi => (h i hi).symm)⟩

theorem zl_prob_Dev (W : Weights) (w : List Step) (a : ℕ) (hB : MeasurableSet (ZlZEv (w.drop (a + 1)))) :
    W.lawN (ZlDev w a) = W.lawN (ZlAev w a) * W.lawN (ZlZEv (w.drop (a + 1))) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  have hsm := strongMarkov_inter W.nu (τ := zl_tauR1) (A := ZlAev w a) (B := ZlZEv (w.drop (a + 1)))
    (fun n => zl_depsBelow_Aev_tau w a n) hB
  have hnull : W.lawN (ZlAev w a \ {ω | zl_tauR1 ω ≠ ⊤}) = 0 := by
    refine measure_mono_null (fun ζ hζ => ?_) (ae_iff.1 (zl_ae_goodSeq W))
    intro hG
    apply hζ.2
    simp only [Set.mem_ofPred_eq, zl_tauR1_of_good hG]
    exact ENat.natCast_ne_top _
  have e1 : iidLaw W.nu (ZlAev w a ∩ {ω | zl_tauR1 ω ≠ ⊤}) = iidLaw W.nu (ZlAev w a) :=
    measure_inter_conull' hnull
  rw [e1] at hsm
  exact hsm

end BipolarBusemann.Internal.Section4

end
