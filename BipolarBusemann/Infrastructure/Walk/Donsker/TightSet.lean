module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Compact subsets of `C(ℝ≥0, ℝ × ℝ)` from oscillation bounds; tightness criterion

For a modulus table `δ : ℕ → ℕ → ℝ` (positive), the set
`tightK δ = {f | f 0 = 0, ∀ N m, osc_{[0,N]}(f, δ N m) ≤ 1/(m+1)}` is compact in the compact-open
topology (Arzelà–Ascoli: `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`, plus closedness).
Consequently a family of random elements of `C(ℝ≥0, ℝ × ℝ)` starting at `0` whose oscillation
moduli are small uniformly in the family has tight laws (`isTightMeasureSet_of_osc`).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BipolarBusemann.Infrastructure.Walk.Donsker

/-- Oscillation of `f` on `[0, N]` at scale `d` is at most `ε`. -/
@[expose] def oscOK (N : ℕ) (d ε : ℝ) : Set C(ℝ≥0, ℝ × ℝ) :=
  {f | ∀ s t : ℝ≥0, s ≤ N → t ≤ N → dist s t ≤ d → dist (f t) (f s) ≤ ε}

/-- The compact set of paths starting at `0` with oscillation moduli `δ N m` at level `1/(m+1)`
on `[0, N]`. -/
@[expose] noncomputable def tightK (δ : ℕ → ℕ → ℝ) : Set C(ℝ≥0, ℝ × ℝ) :=
  {f | f 0 = 0} ∩ ⋂ (N : ℕ) (m : ℕ), oscOK N (δ N m) (1 / ((m : ℝ) + 1))

theorem isClosed_oscOK (N : ℕ) (d ε : ℝ) : IsClosed (oscOK N d ε) := by
  have : oscOK N d ε = ⋂ (s : ℝ≥0) (t : ℝ≥0) (_ : s ≤ N) (_ : t ≤ N) (_ : dist s t ≤ d),
      {f : C(ℝ≥0, ℝ × ℝ) | dist (f t) (f s) ≤ ε} := by
    ext f; simp only [oscOK, mem_ofPred_eq, mem_iInter]
  rw [this]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le ((continuous_eval_const t).dist
    (continuous_eval_const s)) continuous_const

theorem isClosed_tightK (δ : ℕ → ℕ → ℝ) : IsClosed (tightK δ) := by
  refine IsClosed.inter ?_ (isClosed_iInter fun N ↦ isClosed_iInter fun m ↦ isClosed_oscOK _ _ _)
  exact isClosed_eq (continuous_eval_const 0) continuous_const

/-- Bound on the values of a path in `tightK`. -/
theorem dist_le_of_mem_tightK {δ : ℕ → ℕ → ℝ} (hδ : ∀ N m, 0 < δ N m) {f : C(ℝ≥0, ℝ × ℝ)}
    (hf : f ∈ tightK δ) (N : ℕ) :
    ∀ (j : ℕ) (y : ℝ≥0), y ≤ N → (y : ℝ) ≤ j * δ N 0 → dist (f y) 0 ≤ j := by
  intro j
  have hf0 : f 0 = 0 := hf.1
  have hosc : f ∈ oscOK N (δ N 0) (1 / ((0 : ℕ) + 1 : ℝ)) := by
    have := mem_iInter.1 (mem_iInter.1 hf.2 N) 0
    exact this
  induction j with
  | zero =>
    intro y _ hy
    have : y = 0 := by
      have : (y : ℝ) ≤ 0 := by simpa using hy
      exact NNReal.coe_eq_zero.1 (le_antisymm this y.2)
    simp [this, hf0]
  | succ j ih =>
    intro y hyN hy
    set y' : ℝ≥0 := Real.toNNReal ((y : ℝ) - δ N 0) with hy'
    have hy'c : (y' : ℝ) = max ((y : ℝ) - δ N 0) 0 := Real.coe_toNNReal' _
    have hd0 := hδ N 0
    have hy'le : (y' : ℝ) ≤ j * δ N 0 := by
      rw [hy'c]; push_cast at hy
      refine max_le (by linarith) (by positivity)
    have hy'N : y' ≤ N := by
      rw [← NNReal.coe_le_coe, hy'c]
      have hyN' := NNReal.coe_le_coe.2 hyN
      push_cast at hyN' ⊢
      exact max_le (by linarith) (by positivity)
    have hdist : dist y y' ≤ δ N 0 := by
      rw [NNReal.dist_eq, hy'c]
      rcases le_total ((y : ℝ) - δ N 0) 0 with h | h
      · rw [max_eq_right h, sub_zero, abs_of_nonneg (NNReal.coe_nonneg y)]; linarith
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; linarith
    have h1 : dist (f y) (f y') ≤ 1 := by
      have := hosc y y' hyN hy'N hdist
      simpa [dist_comm] using this
    have h2 := ih y' hy'N hy'le
    calc dist (f y) 0 ≤ dist (f y) (f y') + dist (f y') 0 := dist_triangle _ _ _
      _ ≤ 1 + j := add_le_add h1 h2
      _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **Arzelà–Ascoli for `tightK`.** -/
theorem isCompact_tightK {δ : ℕ → ℕ → ℝ} (hδ : ∀ N m, 0 < δ N m) : IsCompact (tightK δ) := by
  have hemb : Topology.IsClosedEmbedding (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} ∘
      (DFunLike.coe : C(ℝ≥0, ℝ × ℝ) → ℝ≥0 → ℝ × ℝ)) :=
    haveI : T2Space (UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.2 fun x ↦
        mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hcl : IsCompact (closure (tightK δ)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set ℝ≥0 | IsCompact K})
      (fun K hK ↦ hK) hemb (s := tightK δ) ?_ ?_
    · intro K hK x hx
      rw [(Metric.uniformity_basis_dist).equicontinuousWithinAt_iff_right]
      intro ε hε
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y ∈ K, y ≤ N := by
        obtain ⟨b, hb⟩ := hK.bddAbove
        obtain ⟨N, hN⟩ := exists_nat_ge b
        exact ⟨N, fun y hy ↦ (hb hy).trans hN⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      have hball : Metric.ball x (δ N m) ∈ 𝓝 x := Metric.ball_mem_nhds _ (hδ N m)
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy hyK
      rintro ⟨f, hf⟩
      have hosc : f ∈ oscOK N (δ N m) (1 / ((m : ℝ) + 1)) :=
        mem_iInter.1 (mem_iInter.1 hf.2 N) m
      have := hosc y x (hN y hyK) (hN x hx) (by simpa [dist_comm] using (Metric.mem_ball.1 hy).le)
      exact lt_of_le_of_lt (by simpa [dist_comm] using this) hm
    · intro K hK x hx
      obtain ⟨N, hN⟩ : ∃ N : ℕ, x ≤ N := exists_nat_ge x
      refine ⟨Metric.closedBall 0 (⌈(x : ℝ) / δ N 0⌉₊ : ℝ), isCompact_closedBall _ _,
        fun f hf ↦ ?_⟩
      have h := dist_le_of_mem_tightK hδ hf N ⌈(x : ℝ) / δ N 0⌉₊ x hN (by
        have := Nat.le_ceil ((x : ℝ) / δ N 0)
        have hd := hδ N 0
        rwa [div_le_iff₀ hd] at this)
      exact Metric.mem_closedBall.2 h
  exact hcl.of_isClosed_subset (isClosed_tightK δ) subset_closure

section tight

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Tightness from uniform oscillation bounds.**  If `Φ n ω` are continuous paths starting at
`0`, measurable in `ω`, and for every `N, ε, η` there is a scale `δ` at which the oscillation of
`Φ n` on `[0, N]` exceeds `ε` with probability at most `η`, uniformly in `n`, then the laws of
`Φ n` form a tight family in `C(ℝ≥0, ℝ × ℝ)`. -/
theorem isTightMeasureSet_of_osc (Φ : ℕ → Ω → C(ℝ≥0, ℝ × ℝ)) (hΦm : ∀ n, Measurable (Φ n))
    (h0 : ∀ n ω, Φ n ω 0 = 0)
    (hosc : ∀ (N : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      P {ω | ∃ s t : ℝ≥0, s ≤ N ∧ t ≤ N ∧ dist s t ≤ δ ∧ ε < dist (Φ n ω t) (Φ n ω s)} ≤
        ENNReal.ofReal η) :
    IsTightMeasureSet {μ | ∃ n, μ = P.map (Φ n)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  have hη : ∀ k : ℕ, 0 < r / 2 / 2 ^ k := fun k ↦ by positivity
  have hex : ∀ N m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      P {ω | ∃ s t : ℝ≥0, s ≤ N ∧ t ≤ N ∧ dist s t ≤ δ ∧
        1 / ((m : ℝ) + 1) < dist (Φ n ω t) (Φ n ω s)} ≤
        ENNReal.ofReal (r / 2 / 2 ^ (Nat.pair N m)) := fun N m ↦
    hosc N _ _ (by positivity) (hη _)
  choose δ hδ hδP using hex
  refine ⟨tightK δ, isCompact_tightK hδ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hK : IsClosed (tightK δ) := isClosed_tightK δ
  rw [Measure.map_apply (hΦm n) hK.isOpen_compl.measurableSet]
  have hsub : Φ n ⁻¹' (tightK δ)ᶜ ⊆ ⋃ p : ℕ × ℕ,
      {ω | ∃ s t : ℝ≥0, s ≤ p.1 ∧ t ≤ p.1 ∧ dist s t ≤ δ p.1 p.2 ∧
        1 / ((p.2 : ℝ) + 1) < dist (Φ n ω t) (Φ n ω s)} := by
    intro ω hω
    simp only [mem_preimage, mem_compl_iff, tightK, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      not_and, not_forall, oscOK, not_le] at hω
    obtain ⟨N, m, s, t, hs, ht, hd, hlt⟩ := hω (h0 n ω)
    exact mem_iUnion.2 ⟨(N, m), s, t, hs, ht, hd, hlt⟩
  calc P (Φ n ⁻¹' (tightK δ)ᶜ) ≤ P (⋃ p : ℕ × ℕ, _) := measure_mono hsub
    _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (r / 2 / 2 ^ (Nat.pair p.1 p.2)) :=
        (measure_iUnion_le _).trans (tsum_le_tsum fun p ↦ hδP p.1 p.2 n)
    _ = ∑' k : ℕ, ENNReal.ofReal (r / 2 / 2 ^ k) :=
        Nat.pairEquiv.tsum_eq (fun k : ℕ ↦ ENNReal.ofReal (r / 2 / 2 ^ k))
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hη k).le) (summable_geometric_two' r),
          tsum_geometric_two']
    _ ≤ ε := hrε

end tight

end BipolarBusemann.Infrastructure.Walk.Donsker
