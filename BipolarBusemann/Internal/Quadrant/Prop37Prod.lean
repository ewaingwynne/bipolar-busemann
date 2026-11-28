/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Sides

/-!
# Prop 3.7, step 9: `μ(E_k(s)) → 1` and the product formula for G6 (packet G5; S37.6, S37.7)

* `ae_cutTime_growth`: a.s. `L̂(T_m) ≥ m` and `R̂(T_m) ≤ -m`;
* `tendsto_measure_Ek`: `μ(E_k(s)) → 1` as `k → ∞` (`bg25:prop4.7`, "`P[E_k] → 1`");
* `product_formula_of_determined`: if the events `A`, `B` agree on `E_k(s)` with the events that the left
  and right parts of the past map `M̂(T_{m_k})` lie in `SA`, `SB` (the determinacy of the finite sides,
  S37.6), then for every `C ∈ F_k`
  `μ(A ∩ B ∩ E_k(s) ∩ C) = ∫_C E[1_A | F_k] E[1_B | F_k] 1_{E_k(s)} dμ`, the formula combined by G6
  with `tendsto_integral_condExp_mul_condExp_mul_indicator`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory Filter Topology

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

/-- Almost surely every cut time `T_m` has `L̂(T_m) ≥ m` and `R̂(T_m) ≤ -m`
(`bg25:prop4.7`, the bound `min{L̂(T_m), -R̂(T_m)} ≥ m`). -/
theorem ae_cutTime_growth (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, (m : ℤ) ≤ (ZwalkN ζ (qCutTime ζ m)).1 ∧ (ZwalkN ζ (qCutTime ζ m)).2 ≤ -(m : ℤ) := by
  filter_upwards [ae_L_nonneg W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ] with
    ζ hL hmono hmem m
  induction m with
  | zero => simp [qCutTime_zero, ZwalkN_zero']
  | succ m ih =>
    obtain ⟨h1, hA, hB⟩ := hmem m
    set n := qCutTime ζ (m + 1) with hn
    have hlt : qCutTime ζ m < n := hmono (Nat.lt_succ_self m)
    have hz := step_east_of_quadA h1 hA
    have hs : ZwalkN ζ n = ZwalkN ζ (n - 1) + (1, -1) := by
      have := ZwalkN_succ_east hz
      rwa [Nat.sub_add_cancel h1] at this
    -- `L̂(n-1) ≥ L̂(T_m)`, `R̂(n) ≤ R̂(T_m) - 1`
    have hLm : (ZwalkN ζ (qCutTime ζ m)).1 ≤ (ZwalkN ζ (n - 1)).1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [qCutTime_zero, ZwalkN_zero']; exact hL _
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨-, -, hBm⟩ := hmem m'
        exact hBm _ (by omega)
    have hRm : (ZwalkN ζ n).2 ≤ (ZwalkN ζ (qCutTime ζ m)).2 - 1 := hA _ hlt
    rw [hs] at *
    simp only [Prod.fst_add, Prod.snd_add] at *
    push_cast
    constructor <;> omega

/-- Almost surely, `ζ ∈ E_k(s)` for all large `k`. -/
theorem ae_eventually_Ek (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (s : ℕ) :
    ∀ᵐ ζ ∂μ, ∀ᶠ k in atTop, ζ ∈ Ek s k := by
  filter_upwards [ae_cutTime_growth W hμ, ae_qMk W hμ] with ζ hg hMk
  have hev : ∀ᶠ k in atTop, s + 1 ≤ qMk ζ k := hMk.2.eventually_ge_atTop (s + 1)
  filter_upwards [hev] with k hk
  obtain ⟨h1, h2⟩ := hg (qMk ζ k)
  constructor
  · have : (s : ℤ) + 1 ≤ (qMk ζ k : ℤ) := by exact_mod_cast hk
    show (s : ℤ) + 1 ≤ (ZwalkN ζ (qCutTime ζ (qMk ζ k))).1
    omega
  · have : (s : ℤ) + 1 ≤ (qMk ζ k : ℤ) := by exact_mod_cast hk
    show (ZwalkN ζ (qCutTime ζ (qMk ζ k))).2 ≤ -((s : ℤ) + 1)
    omega

/-- **`μ(E_k(s)) → 1`** (`bg25:prop4.7`). -/
theorem tendsto_measure_Ek (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (s : ℕ) :
    Tendsto (fun k => μ (Ek s k)) atTop (𝓝 1) := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := Set.univ)
    (As := fun k => Ek s k) atTop MeasurableSet.univ (fun k => measurableSet_Ek s k) (by
      filter_upwards [ae_eventually_Ek W hμ s] with ζ hζ
      filter_upwards [hζ] with k hk
      simp [hk])
  simpa using this

theorem measurableSet_qPast_preimage (k : ℕ) (S : Set (List Step)) :
    MeasurableSet ((fun ζ => qPast ζ k) ⁻¹' S) := by
  have : (fun ζ => qPast ζ k) ⁻¹' S = ⋃ b ∈ S, (fun ζ => qPast ζ k) ⁻¹' {b} := by ext ζ; simp
  rw [this]
  exact MeasurableSet.biUnion S.to_countable fun b _ =>
    (measurable_qPast k) (MeasurableSpace.measurableSet_top (s := {b}))

/-- **Product formula for G6 (conditional helper: `A`, `B` determined by the finite sides on `E_k(s)`).**
Let `A`, `B` be events which, on `E_k(s)`, coincide a.s. with the events that the left (right) part of
the past map `M̂(T_{m_k})` lies in `SA` (`SB`).  Then for every `C ∈ F_k`,
`μ(A ∩ B ∩ E_k(s) ∩ C) = ∫_C E[1_A | F_k] E[1_B | F_k] 1_{E_k(s)} dμ`. -/
theorem product_formula_of_determined (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) {k : ℕ} (hk : 1 ≤ k) (left : Bool) (xdp : XDPKind)
    (SA SB : Set (Option MAll)) (s : ℕ) {Aev Bev : Set (ℕ → Step)}
    (hAm : MeasurableSet Aev) (hBm : MeasurableSet Bev)
    (hA : ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ Aev ↔ qPast ζ k ∈ SL left xdp SA))
    (hB : ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ Bev ↔ qPast ζ k ∈ SR left xdp SB))
    {C : Set (ℕ → Step)} (hC : MeasurableSet[qFilt (hfun xdp) k] C) :
    μ.real (Aev ∩ Bev ∩ Ek s k ∩ C) =
      ∫ ζ in C, μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ * (Ek s k).indicator (fun _ => (1 : ℝ)) ζ ∂μ := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hF : qFilt (hfun xdp) k ≤ (inferInstance : MeasurableSpace (ℕ → Step)) := qFilt_le (hfun xdp) k
  set E := Ek s k with hEdef
  have hEF : MeasurableSet[qFilt (hfun xdp) k] E := measurableSet_Ek_filt xdp s k
  have hEm : MeasurableSet E := measurableSet_Ek s k
  have hCm : MeasurableSet C := hF _ hC
  set SLA : Set (ℕ → Step) := (fun ζ => qPast ζ k) ⁻¹' SL left xdp SA with hSLA
  set SLB : Set (ℕ → Step) := (fun ζ => qPast ζ k) ⁻¹' SR left xdp SB with hSLB
  have hSLAm : MeasurableSet SLA := measurableSet_qPast_preimage k _
  have hSLBm : MeasurableSet SLB := measurableSet_qPast_preimage k _
  have hECF : MeasurableSet[qFilt (hfun xdp) k] (E ∩ C) := hEF.inter hC
  have hECm : MeasurableSet (E ∩ C) := hEm.inter hCm
  -- step 1: replace `Aev ∩ Bev` by the past events on `E`
  have hae1 : (Aev ∩ Bev ∩ E ∩ C : Set (ℕ → Step)) =ᵐ[μ] ((SLA ∩ SLB) ∩ (E ∩ C) : Set (ℕ → Step)) := by
    filter_upwards [hA, hB] with ζ h1 h2
    apply eq_iff_iff.2
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, he⟩, hc⟩
      exact ⟨⟨(h1 he).1 ha, (h2 he).1 hb⟩, he, hc⟩
    · rintro ⟨⟨ha, hb⟩, he, hc⟩
      exact ⟨⟨⟨(h1 he).2 ha, (h2 he).2 hb⟩, he⟩, hc⟩
  have hint1 : Integrable ((SLA ∩ SLB).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hSLAm.inter hSLBm)
  have step1 : μ.real (Aev ∩ Bev ∩ E ∩ C) =
      ∫ ζ in E ∩ C, (SLA ∩ SLB).indicator (fun _ => (1 : ℝ)) ζ ∂μ := by
    rw [measureReal_congr hae1, setIntegral_indicator (hSLAm.inter hSLBm), setIntegral_const,
      smul_eq_mul, mul_one, Set.inter_comm]
  -- step 2: conditional expectation
  have step2 : ∫ ζ in E ∩ C, (SLA ∩ SLB).indicator (fun _ => (1 : ℝ)) ζ ∂μ =
      ∫ ζ in E ∩ C, μ[(SLA ∩ SLB).indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ := by
    have hS : SLA ∩ SLB = (fun ζ => qPast ζ k) ⁻¹' (SL left xdp SA ∩ SR left xdp SB) := rfl
    exact (setIntegral_condExp hF hint1 hECF).symm
  -- step 3: conditional independence
  have step3 : ∫ ζ in E ∩ C, μ[(SLA ∩ SLB).indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ =
      ∫ ζ in E ∩ C, μ[SLA.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[SLB.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ := by
    refine setIntegral_congr_ae hECm ?_
    filter_upwards [condIndep_sides W hμ hk left xdp SA SB s] with ζ hζ hmem
    exact hζ hmem.1
  -- step 4: replace `SLA`, `SLB` by `Aev`, `Bev` on `E`
  have hA1 : E.indicator (fun _ => (1 : ℝ)) * 0 = 0 := by simp
  have hindA : (E.indicator (Aev.indicator fun _ => (1 : ℝ))) =ᵐ[μ]
      E.indicator (SLA.indicator fun _ => (1 : ℝ)) := by
    filter_upwards [hA] with ζ h1
    by_cases he : ζ ∈ E
    · simp only [Set.indicator_of_mem he]
      by_cases ha : ζ ∈ Aev
      · have hz : ζ ∈ SLA := (h1 he).1 ha
        simp [ha, hz]
      · have : ζ ∉ SLA := fun hh => ha ((h1 he).2 hh)
        simp [ha, this]
    · simp [he]
  have hindB : (E.indicator (Bev.indicator fun _ => (1 : ℝ))) =ᵐ[μ]
      E.indicator (SLB.indicator fun _ => (1 : ℝ)) := by
    filter_upwards [hB] with ζ h1
    by_cases he : ζ ∈ E
    · simp only [Set.indicator_of_mem he]
      by_cases hb : ζ ∈ Bev
      · have hz : ζ ∈ SLB := (h1 he).1 hb
        simp [hb, hz]
      · have : ζ ∉ SLB := fun hh => hb ((h1 he).2 hh)
        simp [hb, this]
    · simp [he]
  have hfA : Integrable (Aev.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hAm
  have hfB : Integrable (Bev.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hBm
  have hfA' : Integrable (SLA.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hSLAm
  have hfB' : Integrable (SLB.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hSLBm
  have cA : E.indicator (μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k]) =ᵐ[μ]
      E.indicator (μ[SLA.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k]) :=
    (condExp_indicator hfA hEF).symm.trans ((condExp_congr_ae hindA).trans (condExp_indicator hfA' hEF))
  have cB : E.indicator (μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k]) =ᵐ[μ]
      E.indicator (μ[SLB.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k]) :=
    (condExp_indicator hfB hEF).symm.trans ((condExp_congr_ae hindB).trans (condExp_indicator hfB' hEF))
  have step4 : ∫ ζ in E ∩ C, μ[SLA.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[SLB.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ =
      ∫ ζ in E ∩ C, μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ := by
    refine setIntegral_congr_ae hECm ?_
    filter_upwards [cA, cB] with ζ h1 h2 hmem
    have e1 := h1; have e2 := h2
    simp only [Set.indicator_of_mem hmem.1] at e1 e2
    rw [e1, e2]
  -- step 5: back to an integral over `C` with the indicator of `E`
  have step5 : ∫ ζ in E ∩ C, μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ ∂μ =
      ∫ ζ in C, μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ * E.indicator (fun _ => (1 : ℝ)) ζ ∂μ := by
    have : ∀ ζ, μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ * μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
        E.indicator (fun _ => (1 : ℝ)) ζ =
        E.indicator (fun ζ => μ[Aev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
          μ[Bev.indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ) ζ := by
      intro ζ
      by_cases he : ζ ∈ E <;> simp [he]
    simp_rw [this]
    rw [setIntegral_indicator hEm, Set.inter_comm]
  rw [step1, step2, step3, step4, step5]

end BipolarBusemann.Internal.Quadrant

end
