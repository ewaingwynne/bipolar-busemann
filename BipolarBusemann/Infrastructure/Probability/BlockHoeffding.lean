/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.Probability.FiniteAlphabetHoeffding

/-!
# Window patterns of an i.i.d. two-sided sequence: independent blocks

Let `ν` be a probability measure on a measurable space `S` with measurable singletons and
`μ = Measure.infinitePi (fun _ : ℤ => ν)` the law of an i.i.d. sequence `ξ : ℤ → S`.  For a window
length `w` and `j : ℤ`, `window w j ξ = (ξ (j+1), …, ξ (j+w))`.

* `infinitePi_windowEvent`: `μ {ξ | window w j ξ = a} = ∏ i, ν {a i}` for every `j`.
* `iIndepFun_windowBlocks`: for each residue `s`, the blocks `window w (s + t w)`, `t : ℕ`, are
  independent under `μ` (they use disjoint coordinates).
* `block_hoeffding`: Hoeffding for the empirical frequency of a pattern `a` along one residue class;
* `empFreq_hoeffding`: union bound over the `w` residue classes for the empirical frequency
  `empFreq N w a` of `a` among the `N` windows starting after `0, …, N-1`:
  `P[|empFreq - ∏ ν{a i}| > δ + w/N] ≤ 4 w exp(-2 δ² ⌊N/w⌋)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.BlockHoeffding

variable {S : Type*} [MeasurableSpace S]

/-- The window `(ξ (j+1), …, ξ (j+w))` of a two-sided sequence. -/
def window (w : ℕ) (j : ℤ) (ξ : ℤ → S) : Fin w → S := fun i => ξ (j + 1 + (i : ℕ))

/-- The event that the window starting after `j` equals the pattern `a`. -/
def windowEvent (w : ℕ) (a : Fin w → S) (j : ℤ) : Set (ℤ → S) := {ξ | window w j ξ = a}

/-- The indicator (as a real function) that the window starting after `j` equals `a`. -/
def windowInd (w : ℕ) (a : Fin w → S) (j : ℤ) : (ℤ → S) → ℝ :=
  (windowEvent w a j).indicator fun _ => (1 : ℝ)

theorem measurable_window (w : ℕ) (j : ℤ) : Measurable (window (S := S) w j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

section Meas

variable [MeasurableSingletonClass S]

theorem measurableSet_windowEvent (w : ℕ) (a : Fin w → S) (j : ℤ) :
    MeasurableSet (windowEvent w a j) :=
  measurable_window w j (measurableSet_singleton a)

theorem measurable_windowInd (w : ℕ) (a : Fin w → S) (j : ℤ) : Measurable (windowInd w a j) :=
  measurable_const.indicator (measurableSet_windowEvent w a j)

end Meas

variable {ν : Measure S} [IsProbabilityMeasure ν]

/-- The law of a window of the i.i.d. sequence: product of `ν`. -/
theorem map_window (w : ℕ) (j : ℤ) :
    (Measure.infinitePi fun _ : ℤ => ν).map (window w j) =
      Measure.infinitePi fun _ : Fin w => ν := by
  have hinj : Function.Injective (fun i : Fin w => j + 1 + ((i : ℕ) : ℤ)) := by
    intro i i' h
    simpa [Fin.ext_iff] using h
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) hinj

variable [MeasurableSingletonClass S] in
/-- The probability that a window equals a pattern is the product of the one-point masses. -/
theorem infinitePi_windowEvent (w : ℕ) (a : Fin w → S) (j : ℤ) :
    (Measure.infinitePi fun _ : ℤ => ν) (windowEvent w a j) = ∏ i, ν {a i} := by
  have h : ((Measure.infinitePi fun _ : ℤ => ν).map (window w j)) {a} =
      (Measure.infinitePi fun _ : Fin w => ν) {a} := by rw [map_window]
  rw [Measure.map_apply (measurable_window w j) (measurableSet_singleton a)] at h
  have e : window w j ⁻¹' {a} = windowEvent w a j := rfl
  rw [e] at h
  rw [h]
  have e2 : ({a} : Set (Fin w → S)) = Set.pi (↑(Finset.univ : Finset (Fin w))) fun i => {a i} := by
    ext x; simp [funext_iff]
  rw [e2, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]

/-- The block of residue `s` and index `t`: the window starting after `s + t w`. -/
def block (w s t : ℕ) : (ℤ → S) → Fin w → S := window w ((s : ℤ) + (t : ℤ) * (w : ℤ))

theorem block_inj (w s : ℕ) :
    Function.Injective (fun p : ℕ × Fin w => (s : ℤ) + (p.1 : ℤ) * (w : ℤ) + 1 + ((p.2 : ℕ) : ℤ)) := by
  intro p q h
  have h' : p.1 * w + (p.2 : ℕ) = q.1 * w + (q.2 : ℕ) := by
    have : ((p.1 * w + (p.2 : ℕ) : ℕ) : ℤ) = ((q.1 * w + (q.2 : ℕ) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hp := p.2.2
  have hq := q.2.2
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hp
  have h2 : (p.2 : ℕ) = (q.2 : ℕ) := by
    have := congrArg (· % w) h'
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq, mul_comm] using this
  have h1 : p.1 = q.1 := by
    rw [h2] at h'
    exact Nat.eq_of_mul_eq_mul_right hw (by omega)
  exact Prod.ext h1 (Fin.ext h2)

/-- Blocks of one residue class use disjoint coordinates, hence are independent. -/
theorem iIndepFun_blocks (w s : ℕ) :
    iIndepFun (fun t : ℕ => block (S := S) w s t) (Measure.infinitePi fun _ : ℤ => ν) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  let f : ℕ × Fin w → ℤ := fun p => (s : ℤ) + (p.1 : ℤ) * (w : ℤ) + 1 + ((p.2 : ℕ) : ℤ)
  have h1 : μ.map (fun ω p => ω (f p)) = Measure.infinitePi fun _ : ℕ × Fin w => ν :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) (block_inj w s)
  have h2 : μ.map (fun ω t => block w s t ω) =
      Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin w => ν := by
    have e : (fun ω t => block w s t ω) =
        (MeasurableEquiv.curry ℕ (Fin w) S) ∘ (fun ω p => ω (f p)) := by
      funext ω t i
      simp [block, window, f, MeasurableEquiv.curry]
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
    exact Measure.infinitePi_map_curry (fun _ _ => ν)
  have h3 : ∀ t, μ.map (block w s t) = Measure.infinitePi fun _ : Fin w => ν := fun t =>
    map_window w _
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun t => block (S := S) w s t)
    (fun t => measurable_window w _)).2 ?_
  rw [h2]
  simp_rw [h3]

open scoped Classical in
/-- The Boolean indicator that the window after `j` equals `a`. -/
def windowBool (w : ℕ) (a : Fin w → S) (j : ℤ) (ξ : ℤ → S) : Bool := decide (window w j ξ = a)

omit [MeasurableSpace S] in
theorem windowBool_eq_true (w : ℕ) (a : Fin w → S) (j : ℤ) (ξ : ℤ → S) :
    windowBool w a j ξ = true ↔ ξ ∈ windowEvent w a j := by
  classical
  simp [windowBool, windowEvent]

variable [MeasurableSingletonClass S]

theorem measurable_windowBool (w : ℕ) (a : Fin w → S) (j : ℤ) :
    Measurable (windowBool w a j) := by
  refine measurable_to_bool ?_
  have : windowBool w a j ⁻¹' {true} = windowEvent w a j := by
    ext ξ; simpa using windowBool_eq_true w a j ξ
  rw [this]; exact measurableSet_windowEvent w a j

theorem iIndepFun_windowBool (w s : ℕ) (a : Fin w → S) :
    iIndepFun (fun t : ℕ => windowBool w a ((s : ℤ) + (t : ℤ) * (w : ℤ)))
      (Measure.infinitePi fun _ : ℤ => ν) := by
  classical
  have h := (iIndepFun_blocks (ν := ν) w s).comp (fun _ x => decide (x = a))
    (fun _ => measurable_to_bool (by
      have : (fun x : Fin w → S => decide (x = a)) ⁻¹' {true} = {a} := by ext x; simp
      rw [this]; exact measurableSet_singleton a))
  convert h using 1
  funext t ξ
  simp only [Function.comp, windowBool, block]
  congr

/-- The law of the Boolean window indicator does not depend on the position. -/
theorem map_windowBool (w : ℕ) (a : Fin w → S) (j j' : ℤ) :
    (Measure.infinitePi fun _ : ℤ => ν).map (windowBool w a j) =
      (Measure.infinitePi fun _ : ℤ => ν).map (windowBool w a j') := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have key : ∀ j, μ.map (windowBool w a j) {true} = ∏ i, ν {a i} := by
    intro j
    rw [Measure.map_apply (measurable_windowBool w a j) (measurableSet_singleton _)]
    have : windowBool w a j ⁻¹' {true} = windowEvent w a j := by
      ext ξ; simpa using windowBool_eq_true w a j ξ
    rw [this]; exact infinitePi_windowEvent w a j
  have key' : ∀ j, μ.map (windowBool w a j) {false} = 1 - ∏ i, ν {a i} := by
    intro j
    rw [Measure.map_apply (measurable_windowBool w a j) (measurableSet_singleton _)]
    have : windowBool w a j ⁻¹' {false} = (windowEvent w a j)ᶜ := by
      ext ξ
      have := windowBool_eq_true w a j ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      rw [← this]; simp
    rw [this, measure_compl (measurableSet_windowEvent w a j) (measure_ne_top _ _),
      measure_univ, infinitePi_windowEvent]
  refine Measure.ext_of_singleton fun b => ?_
  cases b
  · rw [key', key']
  · rw [key, key]

theorem map_windowBool_true (w : ℕ) (a : Fin w → S) (j : ℤ) :
    ((Measure.infinitePi fun _ : ℤ => ν).map (windowBool w a j)) {true} = ∏ i, ν {a i} := by
  rw [Measure.map_apply (measurable_windowBool w a j) (measurableSet_singleton _)]
  have : windowBool w a j ⁻¹' {true} = windowEvent w a j := by
    ext ξ; simpa using windowBool_eq_true w a j ξ
  rw [this]; exact infinitePi_windowEvent w a j

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem windowBool_ind (w : ℕ) (a : Fin w → S) (j : ℤ) (ξ : ℤ → S) :
    (if windowBool w a j ξ = true then (1 : ℝ) else 0) = windowInd w a j ξ := by
  by_cases h : ξ ∈ windowEvent w a j
  · simp [windowInd, Set.indicator_of_mem h, (windowBool_eq_true w a j ξ).2 h]
  · have : windowBool w a j ξ ≠ true := fun h' => h ((windowBool_eq_true w a j ξ).1 h')
    simp [windowInd, Set.indicator_of_notMem h, this]

/-- Hoeffding for the empirical frequency of a window pattern along one residue class. -/
theorem block_hoeffding (w s L : ℕ) (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ) (a : Fin w → S) :
    (Measure.infinitePi fun _ : ℤ => ν).real
      {ω | δ < |(L : ℝ)⁻¹ * ∑ t ∈ range L, windowInd w a ((s : ℤ) + (t : ℤ) * (w : ℤ)) ω
          - ∏ i, ν.real {a i}|} ≤ 4 * Real.exp (-2 * δ ^ 2 * L) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  set ν' : Measure Bool := μ.map (windowBool w a 0) with hν'
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_windowBool w a 0).aemeasurable).2 inferInstance
  have hH := DirectedDistances.Probability.finiteAlphabetHoeffding (μ := μ) (ν := ν')
    (X := fun t : ℕ => windowBool w a ((s : ℤ) + (t : ℤ) * (w : ℤ)))
    (fun t => measurable_windowBool w a _) (iIndepFun_windowBool w s a)
    (fun t => map_windowBool w a _ _) L hL δ hδ
  have hq : ν'.real {true} = ∏ i, ν.real {a i} := by
    rw [Measure.real, hν', map_windowBool_true, ENNReal.toReal_prod]
    rfl
  refine le_trans (measureReal_mono ?_) (hH.trans (le_of_eq ?_))
  · intro ω hω
    refine ⟨true, ?_⟩
    have hω' : δ < |(L : ℝ)⁻¹ * ∑ t ∈ range L, windowInd w a ((s : ℤ) + (t : ℤ) * (w : ℤ)) ω
          - ∏ i, ν.real {a i}| := hω
    change δ < |_|
    rw [hq]
    convert hω' using 6 with t ht
    rw [← windowBool_ind]
    congr

  · simp; ring

section Det


theorem sum_range_mul_decomp (g : ℕ → ℝ) (w : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (L * w), g j = ∑ s ∈ range w, ∑ t ∈ range L, g (s + t * w) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∀ s ∈ range w, ∑ t ∈ range (L + 1), g (s + t * w) =
        ∑ t ∈ range L, g (s + t * w) + g (L * w + s) := by
      intro s _
      rw [Finset.sum_range_succ, add_comm s (L * w)]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]

theorem empirical_close (g : ℕ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N w : ℕ) (hw : 0 < w) (hL : 0 < N / w)
    (h : ∀ s < w, |((N / w : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (N / w), g (s + t * w) - p| ≤ δ) :
    |(N : ℝ)⁻¹ * ∑ j ∈ range N, g j - p| ≤ δ + (w : ℝ) / N := by
  set L := N / w with hLdef
  have hLw : L * w ≤ N := by rw [hLdef]; exact Nat.div_mul_le_self N w
  have hNw : N < L * w + w := by
    have := Nat.lt_div_mul_add (a := N) hw
    rw [hLdef]; exact this
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hL hw) hLw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hLwr : (L : ℝ) * w ≤ N := by exact_mod_cast hLw
  have hrem : (N : ℝ) - L * w ≤ w := by
    have : (N : ℝ) < L * w + w := by exact_mod_cast hNw
    linarith
  -- split the sum
  have hsplit : ∑ j ∈ range N, g j = ∑ j ∈ range (L * w), g j + ∑ j ∈ Ico (L * w) N, g j := by
    rw [Finset.sum_range_add_sum_Ico _ hLw]
  have hR0 : 0 ≤ ∑ j ∈ Ico (L * w) N, g j := Finset.sum_nonneg fun j _ => hg0 j
  have hR1 : ∑ j ∈ Ico (L * w) N, g j ≤ (N : ℝ) - L * w := by
    calc ∑ j ∈ Ico (L * w) N, g j ≤ ∑ j ∈ Ico (L * w) N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hg1 j
      _ = (N : ℝ) - L * w := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hLw]
          push_cast; ring
  -- residue sums
  have hres : ∀ s ∈ range w, |∑ t ∈ range L, g (s + t * w) - L * p| ≤ L * δ := by
    intro s hs
    have := h s (Finset.mem_range.1 hs)
    have e : ∑ t ∈ range L, g (s + t * w) - L * p =
        L * ((L : ℝ)⁻¹ * ∑ t ∈ range L, g (s + t * w) - p) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hLr]
    exact mul_le_mul_of_nonneg_left this hLr.le
  have hmain : |∑ j ∈ range N, g j - N * p| ≤ N * δ + w := by
    have e1 : ∑ j ∈ range N, g j - N * p =
        ∑ s ∈ range w, (∑ t ∈ range L, g (s + t * w) - L * p)
          + (∑ j ∈ Ico (L * w) N, g j - ((N : ℝ) - L * w) * p) := by
      rw [hsplit, sum_range_mul_decomp, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have e2 : |∑ s ∈ range w, (∑ t ∈ range L, g (s + t * w) - L * p)| ≤ w * (L * δ) := by
      calc _ ≤ ∑ s ∈ range w, |∑ t ∈ range L, g (s + t * w) - L * p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ range w, (L * δ) := Finset.sum_le_sum hres
        _ = w * (L * δ) := by simp
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (h 0 hw)
    have e3 : |∑ j ∈ Ico (L * w) N, g j - ((N : ℝ) - L * w) * p| ≤ w := by
      have hm : 0 ≤ ((N : ℝ) - L * w) * p := mul_nonneg (by linarith) hp0
      have hm2 : ((N : ℝ) - L * w) * p ≤ (N : ℝ) - L * w :=
        mul_le_of_le_one_right (by linarith) hp1
      rw [abs_le]; constructor <;> linarith
    rw [e1]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ w * (L * δ) + w := add_le_add e2 e3
      _ ≤ N * δ + w := by
          have : (w : ℝ) * (L * δ) = (L * w) * δ := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_right hLwr hδ0
          linarith
  have e : (N : ℝ)⁻¹ * ∑ j ∈ range N, g j - p = (N : ℝ)⁻¹ * (∑ j ∈ range N, g j - N * p) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hNr)]
  calc (N : ℝ)⁻¹ * |∑ j ∈ range N, g j - N * p| ≤ (N : ℝ)⁻¹ * (N * δ + w) :=
        mul_le_mul_of_nonneg_left hmain (inv_pos.2 hNr).le
    _ = δ + w / N := by field_simp

end Det

omit [MeasurableSingletonClass S] in
/-- The pattern probability `∏ ν {a i}` as a real number lies in `[0, 1]`. -/
theorem prodReal_mem_Icc (w : ℕ) (a : Fin w → S) :
    0 ≤ ∏ i, ν.real {a i} ∧ ∏ i, ν.real {a i} ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => measureReal_nonneg,
    Finset.prod_le_one₀ (fun i _ => measureReal_nonneg) fun i _ => by
      simp⟩

/-- The empirical frequency of the pattern `a` among the `N` windows starting after `0, …, N-1`. -/
def empFreq (N w : ℕ) (a : Fin w → S) (ω : ℤ → S) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ range N, windowInd w a (j : ℤ) ω

theorem measurable_empFreq (N w : ℕ) (a : Fin w → S) : Measurable (empFreq N w a) := by
  unfold empFreq
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_windowInd w a _)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem empFreq_nonneg (N w : ℕ) (a : Fin w → S) (ω : ℤ → S) : 0 ≤ empFreq N w a ω := by
  unfold empFreq
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem empFreq_le_one (N w : ℕ) (a : Fin w → S) (ω : ℤ → S) (hN : 0 < N) :
    empFreq N w a ω ≤ 1 := by
  unfold empFreq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have : ∑ j ∈ range N, windowInd w a (j : ℤ) ω ≤ N := by
    calc _ ≤ ∑ j ∈ range N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = N := by simp
  rw [inv_mul_le_iff₀ hNr]; linarith

/-- Hoeffding plus a union bound over the `w` residue classes: with `N` windows, the empirical
frequency of the pattern `a` is within `δ + w / N` of `∏ ν {a i}` except on an event of probability
at most `4 w exp (-2 δ² ⌊N / w⌋)`. -/
theorem empFreq_hoeffding (w N : ℕ) (hw : 0 < w) (hL : 0 < N / w) (δ : ℝ) (hδ : 0 < δ)
    (a : Fin w → S) :
    (Measure.infinitePi fun _ : ℤ => ν).real
      {ω | δ + (w : ℝ) / N < |empFreq N w a ω - ∏ i, ν.real {a i}|} ≤
      4 * w * Real.exp (-2 * δ ^ 2 * ((N / w : ℕ) : ℝ)) := by
  set μ : Measure (ℤ → S) := Measure.infinitePi fun _ : ℤ => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set B : ℕ → Set (ℤ → S) := fun s => {ω | δ < |(((N / w : ℕ) : ℝ))⁻¹ *
      ∑ t ∈ range (N / w), windowInd w a ((s : ℤ) + (t : ℤ) * (w : ℤ)) ω
        - ∏ i, ν.real {a i}|} with hB
  have hsub : {ω | δ + (w : ℝ) / N < |empFreq N w a ω - ∏ i, ν.real {a i}|} ⊆
      ⋃ s ∈ range w, B s := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    refine absurd (empirical_close (fun j => windowInd w a (j : ℤ) ω) ?_ ?_
      (prodReal_mem_Icc w a).1 (prodReal_mem_Icc w a).2 N w hw hL (δ := δ) ?_) (not_le.2 hω)
    · intro j; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro j; exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · intro s hs
      have := hcon s (Finset.mem_range.2 hs)
      simp only [hB, Set.mem_ofPred_eq, not_lt] at this
      simpa [Nat.cast_add, Nat.cast_mul] using this
  calc μ.real _ ≤ μ.real (⋃ s ∈ range w, B s) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ range w, μ.real (B s) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ range w, 4 * Real.exp (-2 * δ ^ 2 * ((N / w : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun s _ => block_hoeffding w s (N / w) hL δ hδ a
    _ = 4 * w * Real.exp (-2 * δ ^ 2 * ((N / w : ℕ) : ℝ)) := by
        simp; ring

end BipolarBusemann.Infrastructure.BlockHoeffding
