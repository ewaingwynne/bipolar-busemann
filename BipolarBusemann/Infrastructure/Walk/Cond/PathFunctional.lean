module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvSlutsky

/-!
# The killed-path functional on `C(ℝ≥0, ℝ × ℝ)` and its weak continuity (packet IP3, deliverable 1)

For a parameter `θ = (a, τ) ∈ ℝ × (Fin (k+1) → ℝ)` (a start level `a` of the first coordinate and a
time grid `τ`) and a continuous planar path `ω`, put `T = τ_last` and

* `shiftPts θ ω i = (a + ω₁(τ_i), ω₂(τ_i))`,
* `wgt θ ω = a + ω₁(T)`,
* `minVal θ ω = min_{s ≤ T} (a + ω₁(s))`.

The functional `Fn G φ K (θ, ω) = G(shiftPts) · (min (max wgt 0) K) · φ(minVal)` is jointly continuous
(`continuous_Fn`) and bounded for bounded `G` and `φ ∈ [0,1]`; with `φ(m) = 1{m > 0}` it is the Doob
weight `X_T 1{inf X > 0}` (truncated at `K`) of the route to step V3.  Weak convergence of the paths
together with convergence of the parameters gives convergence of the integrals
(`tendsto_integral_Fn`); the indicator is handled by sandwiching it with continuous `φ`.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal

namespace BipolarBusemann.Infrastructure.Walk.Cond

@[expose] public section

noncomputable section

/-- Parameter pairs `(a, τ)`. -/
abbrev Par (k : ℕ) : Type := ℝ × (Fin (k + 1) → ℝ)

/-- **Slutsky with a deterministic parameter.**  If `X_i ⇒ Z` in a separable pseudo-metrisable space
and `θ_i → θ₀` is deterministic, then `(X_i, θ_i) ⇒ (Z, θ₀)`. -/
theorem tendstoInDistribution_prod_const_param {ι Ω Ω' E T : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ') (θ : ι → T) (θ₀ : T)
    (hθ : Tendsto θ l (𝓝 θ₀)) :
    TendstoInDistribution (fun i ω ↦ (X i ω, θ i)) l (fun ω ↦ (Z ω, θ₀)) (fun _ ↦ μ) μ' := by
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have h1 : TendstoInDistribution (fun i ω ↦ (X i ω, θ₀)) l (fun ω ↦ (Z ω, θ₀)) (fun _ ↦ μ) μ' :=
    hXZ.continuous_comp (g := fun x ↦ (x, θ₀)) (by fun_prop)
  refine BipolarBusemann.Infrastructure.Walk.Donsker.tendstoInDistribution_of_tendsto_dist h1
    (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · exact (hXZ.forall_aemeasurable i).prodMk aemeasurable_const
  · simp only [Prod.dist_eq, dist_self, dist_comm]
    exact aemeasurable_const
  · intro ε hε
    have : ∀ᶠ i in l, dist (θ i) θ₀ < ε := (Metric.tendsto_nhds.1 hθ) ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [this] with i hi
    have : {ω : Ω | ε ≤ dist ((X i ω, θ i)) ((X i ω, θ₀))} = ∅ := by
      ext ω
      simp [Prod.dist_eq, dist_self]
      exact hi
    rw [this]; simp

/-- The value of a planar path at a real time (negative times read `0`). -/
def pathAt (ω : C(ℝ≥0, ℝ × ℝ)) (s : ℝ) : ℝ × ℝ := ω s.toNNReal

theorem continuous_pathAt : Continuous fun p : C(ℝ≥0, ℝ × ℝ) × ℝ ↦ pathAt p.1 p.2 :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))

variable {k : ℕ}

/-- The values `(a + ω₁(τ_i), ω₂(τ_i))`. -/
def shiftPts (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) : Fin (k + 1) → ℝ × ℝ :=
  fun i ↦ (θ.1 + (pathAt ω (θ.2 i)).1, (pathAt ω (θ.2 i)).2)

/-- The weight `a + ω₁(T)`, `T = τ_last`. -/
def wgt (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) : ℝ := θ.1 + (pathAt ω (θ.2 (Fin.last k))).1

/-- The running minimum `min_{0 ≤ s ≤ T} (a + ω₁(s))`, `T = τ_last`, as an infimum over `[0,1]`. -/
def minVal (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) : ℝ :=
  sInf ((fun u : ℝ ↦ θ.1 + (pathAt ω (u * θ.2 (Fin.last k))).1) '' Set.Icc (0 : ℝ) 1)

theorem continuous_shiftPts : Continuous fun p : Par k × C(ℝ≥0, ℝ × ℝ) ↦ shiftPts p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  have h : Continuous fun p : Par k × C(ℝ≥0, ℝ × ℝ) ↦ pathAt p.2 (p.1.2 i) :=
    continuous_pathAt.comp (continuous_snd.prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))
  exact ((continuous_fst.comp continuous_fst).add (continuous_fst.comp h)).prodMk
    (continuous_snd.comp h)

theorem continuous_wgt : Continuous fun p : Par k × C(ℝ≥0, ℝ × ℝ) ↦ wgt p.1 p.2 := by
  have h : Continuous fun p : Par k × C(ℝ≥0, ℝ × ℝ) ↦ pathAt p.2 (p.1.2 (Fin.last k)) :=
    continuous_pathAt.comp (continuous_snd.prodMk
      ((continuous_apply _).comp (continuous_snd.comp continuous_fst)))
  exact (continuous_fst.comp continuous_fst).add (continuous_fst.comp h)

theorem continuous_minVal : Continuous fun p : Par k × C(ℝ≥0, ℝ × ℝ) ↦ minVal p.1 p.2 := by
  refine IsCompact.continuous_sInf (f := fun (p : Par k × C(ℝ≥0, ℝ × ℝ)) (u : ℝ) ↦
    p.1.1 + (pathAt p.2 (u * p.1.2 (Fin.last k))).1) isCompact_Icc ?_
  have h : Continuous fun q : (Par k × C(ℝ≥0, ℝ × ℝ)) × ℝ ↦
      pathAt q.1.2 (q.2 * q.1.1.2 (Fin.last k)) :=
    continuous_pathAt.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul ((continuous_apply _).comp (continuous_snd.comp
        (continuous_fst.comp continuous_fst)))))
  exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).add (continuous_fst.comp h)

theorem continuous_pathAt_left (ω : C(ℝ≥0, ℝ × ℝ)) : Continuous (pathAt ω) :=
  ω.continuous.comp continuous_real_toNNReal

theorem continuous_minVal_fun (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) :
    Continuous fun u : ℝ ↦ θ.1 + (pathAt ω (u * θ.2 (Fin.last k))).1 :=
  continuous_const.add (continuous_fst.comp ((continuous_pathAt_left ω).comp
    (continuous_id.mul continuous_const)))

theorem exists_minVal_eq (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, minVal θ ω = θ.1 + (pathAt ω (u * θ.2 (Fin.last k))).1 := by
  have hc := (isCompact_Icc.image (continuous_minVal_fun θ ω)).sInf_mem
    ((Set.nonempty_Icc.2 (zero_le_one' ℝ)).image _)
  obtain ⟨u, hu, e⟩ := hc
  exact ⟨u, hu, e.symm⟩

theorem minVal_le (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    minVal θ ω ≤ θ.1 + (pathAt ω (u * θ.2 (Fin.last k))).1 :=
  csInf_le (isCompact_Icc.image (continuous_minVal_fun θ ω)).bddBelow ⟨u, hu, rfl⟩

theorem exists_mul_eq_of_mem {T s : ℝ} (hT : 0 ≤ T) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, u * T = s := by
  rcases hT.eq_or_lt with rfl | hT'
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hsT hs0]⟩
  · exact ⟨s / T, ⟨div_nonneg hs0 hT, (div_le_one hT').2 hsT⟩, by field_simp⟩

/-- `min_{s ≤ T}(a + ω₁(s)) ≥ 0` iff `a + ω₁(s) ≥ 0` for all `s ∈ [0, T]` (`T ≥ 0`). -/
theorem minVal_nonneg_iff (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) (hT : 0 ≤ θ.2 (Fin.last k)) :
    0 ≤ minVal θ ω ↔ ∀ s : ℝ, 0 ≤ s → s ≤ θ.2 (Fin.last k) → 0 ≤ θ.1 + (pathAt ω s).1 := by
  constructor
  · intro h s hs0 hsT
    obtain ⟨u, hu, e⟩ := exists_mul_eq_of_mem hT hs0 hsT
    have := minVal_le θ ω hu
    rw [e] at this
    linarith
  · intro h
    obtain ⟨u, hu, e⟩ := exists_minVal_eq θ ω
    rw [e]
    exact h _ (mul_nonneg hu.1 hT) (by nlinarith [hu.1, hu.2])

/-- `min_{s ≤ T}(a + ω₁(s)) > 0` iff `a + ω₁(s) > 0` for all `s ∈ [0, T]` (`T ≥ 0`). -/
theorem minVal_pos_iff (θ : Par k) (ω : C(ℝ≥0, ℝ × ℝ)) (hT : 0 ≤ θ.2 (Fin.last k)) :
    0 < minVal θ ω ↔ ∀ s : ℝ, 0 ≤ s → s ≤ θ.2 (Fin.last k) → 0 < θ.1 + (pathAt ω s).1 := by
  constructor
  · intro h s hs0 hsT
    obtain ⟨u, hu, e⟩ := exists_mul_eq_of_mem hT hs0 hsT
    have := minVal_le θ ω hu
    rw [e] at this
    linarith
  · intro h
    obtain ⟨u, hu, e⟩ := exists_minVal_eq θ ω
    rw [e]
    exact h _ (mul_nonneg hu.1 hT) (by nlinarith [hu.1, hu.2])

/-- The truncated weighted functional. -/
def Fn (G : (Fin (k + 1) → ℝ × ℝ) → ℝ) (φ : ℝ → ℝ) (K : ℝ) (p : Par k × C(ℝ≥0, ℝ × ℝ)) : ℝ :=
  G (shiftPts p.1 p.2) * (min (max (wgt p.1 p.2) 0) K * φ (minVal p.1 p.2))

theorem continuous_Fn {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (K : ℝ) : Continuous (Fn G φ K : Par k × C(ℝ≥0, ℝ × ℝ) → ℝ) := by
  unfold Fn
  exact (hG.comp continuous_shiftPts).mul
    ((((continuous_wgt.max continuous_const).min continuous_const)).mul
      (hφ.comp continuous_minVal))

theorem abs_Fn_le {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} {C : ℝ} (hGb : ∀ x, |G x| ≤ C) {φ : ℝ → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (p : Par k × C(ℝ≥0, ℝ × ℝ)) : |Fn G φ K p| ≤ C * K := by
  unfold Fn
  have h0 : 0 ≤ min (max (wgt p.1 p.2) 0) K := le_min (le_max_right _ _) hK
  have h1 : min (max (wgt p.1 p.2) 0) K ≤ K := min_le_right _ _
  have hC : 0 ≤ C := (abs_nonneg _).trans (hGb 0)
  rw [abs_mul, abs_of_nonneg (mul_nonneg h0 (hφ0 _))]
  refine mul_le_mul (hGb _) ?_ (mul_nonneg h0 (hφ0 _)) hC
  calc _ ≤ min (max (wgt p.1 p.2) 0) K * 1 := mul_le_mul_of_nonneg_left (hφ1 _) h0
    _ ≤ K := by linarith

theorem measurable_Fn_comp {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (K : ℝ) (θ : Par k) {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → C(ℝ≥0, ℝ × ℝ)} (hX : Measurable X) :
    Measurable fun ω ↦ Fn G φ K (θ, X ω) := by
  unfold Fn
  have h1 : Measurable fun ω ↦ shiftPts θ (X ω) :=
    (continuous_shiftPts.comp (continuous_const.prodMk continuous_id)).measurable.comp hX
  have h2 : Measurable fun ω ↦ wgt θ (X ω) :=
    (continuous_wgt.comp (continuous_const.prodMk continuous_id)).measurable.comp hX
  have h3 : Measurable fun ω ↦ minVal θ (X ω) :=
    (continuous_minVal.comp (continuous_const.prodMk continuous_id)).measurable.comp hX
  exact (hG.measurable.comp h1).mul (((h2.max measurable_const).min measurable_const).mul
    (hφ.comp h3))

theorem Fn_mono {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG0 : ∀ z, 0 ≤ G z) {φ ψ : ℝ → ℝ}
    (hφψ : ∀ m, φ m ≤ ψ m) {K : ℝ} (hK : 0 ≤ K) (p : Par k × C(ℝ≥0, ℝ × ℝ)) :
    Fn G φ K p ≤ Fn G ψ K p := by
  unfold Fn
  have h0 : 0 ≤ min (max (wgt p.1 p.2) 0) K := le_min (le_max_right _ _) hK
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφψ _) h0) (hG0 _)

theorem Fn_nonneg {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG0 : ∀ z, 0 ≤ G z) {φ : ℝ → ℝ}
    (hφ0 : ∀ m, 0 ≤ φ m) {K : ℝ} (hK : 0 ≤ K) (p : Par k × C(ℝ≥0, ℝ × ℝ)) : 0 ≤ Fn G φ K p := by
  unfold Fn
  have h0 : 0 ≤ min (max (wgt p.1 p.2) 0) K := le_min (le_max_right _ _) hK
  exact mul_nonneg (hG0 _) (mul_nonneg h0 (hφ0 _))

/-- **Weak continuity of the killed functional.**  If the paths `X_i` converge in distribution to
`Z` and the parameters converge, the integrals of `Fn` converge. -/
theorem tendsto_integral_Fn {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → C(ℝ≥0, ℝ × ℝ)}
    {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    {G : (Fin (k + 1) → ℝ × ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hGb : ∀ x, |G x| ≤ C)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) (θ : ι → Par k) (θ₀ : Par k) (hθ : Tendsto θ l (𝓝 θ₀)) :
    Tendsto (fun i ↦ ∫ ω, Fn G φ K (θ i, X i ω) ∂μ) l
      (𝓝 (∫ ω', Fn G φ K (θ₀, Z ω') ∂μ')) := by
  have h := tendstoInDistribution_prod_const_param hXZ θ θ₀ hθ
  have hg : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × Par k ↦ Fn G φ K (q.2, q.1) :=
    (continuous_Fn hG hφ K).comp (continuous_snd.prodMk continuous_fst)
  let f : (C(ℝ≥0, ℝ × ℝ) × Par k) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨_, hg⟩ (2 * (C * K)) (fun x y ↦ by
      have h1 := abs_Fn_le hGb hφ0 hφ1 hK (x.2, x.1)
      have h2 := abs_Fn_le hGb hφ0 hφ1 hK (y.2, y.1)
      rw [Real.dist_eq]
      change |Fn G φ K (x.2, x.1) - Fn G φ K (y.2, y.1)| ≤ 2 * (C * K)
      calc _ ≤ |Fn G φ K (x.2, x.1)| + |Fn G φ K (y.2, y.1)| := abs_sub _ _
        _ ≤ _ := by linarith)
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h f
  exact this

end

end

end BipolarBusemann.Infrastructure.Walk.Cond
