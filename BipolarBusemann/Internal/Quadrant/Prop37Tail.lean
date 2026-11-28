/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.Probability.IIDHewittSavage
public import BipolarBusemann.Internal.Quadrant.Prop37TailInv

/-!
# Prop 3.7, tail triviality, step 4: the Hewitt–Savage argument (packet G6; S37.7)

`tail_trivial`: every event of `⨅ k, qFiltN μ X k` has `μ`-probability `0` or `1`
(`bg25:lem4.15#hewitt-savage`).

Proof.  Each `F'_k = F_{k+1} ∨ 𝒩` event is a.e. a set `{qPhi (k+1) ∈ H_k}`, which a.e. is `Zs⁻¹ B_k`
for a measurable set `B_k` of segment sequences (`ae_qPhi_eq_zPsi`).  All the `B_k` agree a.e. under the
law of `Zs`, which is the i.i.d. product law.  For a permutation `σ` of the first `N` indices,
`σ⁻¹ B_k` and `B_k` differ only on `{zMk z (k+1) < N}`, whose probability tends to `0`
(`m_k → ∞`).  Hence `B_0` is a.e. invariant under all finite permutations; `⋂_σ σ⁻¹ B_0` is exactly
invariant, a.e. equal to `B_0`, and `iid_sequence_hs_zero_one` applies.
-/

@[expose] public section

noncomputable section

open scoped Classical symmDiff
open MeasureTheory Filter Topology

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

/-- Permutations of `ℕ` moving finitely many points. -/
def FinPerm : Type := {σ : Equiv.Perm ℕ // {i | σ i ≠ i}.Finite}

theorem finPerm_fixes (σ : FinPerm) : ∃ N, ∀ i, N ≤ i → σ.1 i = i := by
  refine ⟨σ.2.toFinset.sup id + 1, fun i hi => ?_⟩
  by_contra h
  have : i ∈ σ.2.toFinset := by simpa using h
  have := Finset.le_sup (f := id) this
  simp only [id] at this
  omega

instance : Countable FinPerm := by
  refine Function.Injective.countable
    (f := fun σ : FinPerm => (List.range (σ.2.toFinset.sup id + 1)).map σ.1) ?_
  intro σ σ' h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_range] at hl
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i < σ.2.toFinset.sup id + 1
  · have := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_range hi, hl ▸ hi, Option.map_some] at this
    · have hi' : i < σ'.2.toFinset.sup id + 1 := hl ▸ hi
      simpa [List.getElem?_range hi'] using this
  · have h1 : σ.1 i = i := by
      by_contra hne
      have : i ∈ σ.2.toFinset := by simpa using hne
      have := Finset.le_sup (f := id) this
      simp only [id] at this
      omega
    have h2 : σ'.1 i = i := by
      by_contra hne
      have : i ∈ σ'.2.toFinset := by simpa using hne
      have := Finset.le_sup (f := id) this
      simp only [id] at this
      omega
    rw [h1, h2]

def finPermMul (τ ρ : FinPerm) : FinPerm :=
  ⟨τ.1 * ρ.1, by
    refine (τ.2.union ρ.2).subset fun i hi => ?_
    by_cases h : ρ.1 i = i
    · left; simpa [Equiv.Perm.mul_apply, h] using hi
    · right; exact h⟩

def finPermInv (τ : FinPerm) : FinPerm :=
  ⟨τ.1⁻¹, τ.2.subset fun i hi => by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    intro h
    exact hi (Equiv.Perm.inv_eq_iff_eq.2 h.symm)⟩

section Main

local instance instMSWords'' : MeasurableSpace (List Step) := ⊤

local instance instDiscWords'' : DiscreteMeasurableSpace (List Step) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem measurable_Zs : Measurable Zs :=
  measurable_pi_iff.2 fun j => measurable_to_countable' fun w => measurableSet_qZ_eq (j + 1) w

/-- The law of the segment sequence is the i.i.d. product law. -/
theorem map_Zs_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    μ.map Zs = Measure.infinitePi (fun _ : ℕ => μ.map (fun ζ => qZ ζ 1)) := by
  have hZm : ∀ j, Measurable fun ζ : ℕ → Step => qZ ζ (j + 1) := fun j =>
    measurable_to_countable' fun w => measurableSet_qZ_eq (j + 1) w
  have h1 := (quad_iIndepFun W hμ).map_fun_eq_infinitePi_map hZm
  have h2 : ∀ j, μ.map (fun ζ : ℕ → Step => qZ ζ (j + 1)) = μ.map (fun ζ => qZ ζ 1) := fun j =>
    Measure.ext fun S hS => by
      rw [Measure.map_apply (hZm j) hS, Measure.map_apply (hZm 0) hS]
      exact quad_Z_succ_mem W hμ j S
  have h3 : (fun j => μ.map (fun ζ : ℕ → Step => qZ ζ (j + 1))) = fun _ => μ.map (fun ζ => qZ ζ 1) :=
    funext h2
  rw [h3] at h1
  exact h1

theorem tail_ae_eq {μ : Measure (ℕ → Step)} (X : XDPKind) (k : ℕ)
    {E : Set (ℕ → Step)} (hE : MeasurableSet[qFiltN μ X k] E) :
    ∃ H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ), MeasurableSet H ∧
      E =ᵐ[μ] qPhi (hfun X) (k + 1) ⁻¹' H := by
  obtain ⟨s', hs', hEs⟩ := sup_nullSigma_le_aeClosure (m := qFilt (hfun X) (k + 1)) μ E hE
  obtain ⟨H, hH, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs'
  exact ⟨H, hH, hEs⟩

theorem tendsto_measure_zMk_lt (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (N : ℕ) :
    Tendsto (fun k => (μ.map Zs) {z | zMk z (k + 1) < N}) atTop (𝓝 0) := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hmeas : ∀ k, MeasurableSet {z : ℕ → List Step | zMk z (k + 1) < N} := fun k =>
    measurableSet_lt (measurable_zMk (k + 1)) measurable_const
  have e : ∀ k, (μ.map Zs) {z | zMk z (k + 1) < N} = μ {ζ | qMk ζ (k + 1) < N} := by
    intro k
    rw [Measure.map_apply measurable_Zs (hmeas k)]
    refine measure_congr ?_
    filter_upwards [ae_zMk_Zs W hμ] with ζ h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eq_iff_iff]
    rw [h (k + 1) (by omega)]
  simp_rw [e]
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := (∅ : Set (ℕ → Step)))
    (As := fun k => {ζ | qMk ζ (k + 1) < N}) atTop MeasurableSet.empty
    (fun k => measurableSet_lt (measurable_qMk (k + 1)) measurable_const) (by
      filter_upwards [ae_qMk W hμ] with ζ hζ
      have h1 : Tendsto (fun k => qMk ζ (k + 1)) atTop atTop :=
        hζ.2.comp (tendsto_add_atTop_nat 1)
      filter_upwards [h1.eventually_ge_atTop N] with k hk
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hk)
  simpa using this

/-- The `Θ`-valued generating variables, as sets of segment sequences. -/
def tailSet (X : XDPKind) (H : ℕ → Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)) (k : ℕ) :
    Set (ℕ → List Step) := {z | zPsi X (k + 1) z ∈ H k}

theorem measurableSet_tailSet (X : XDPKind) {H : ℕ → Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)}
    (hH : ∀ k, MeasurableSet (H k)) (k : ℕ) : MeasurableSet (tailSet X H k) :=
  (measurable_zPsi X (k + 1)) (hH k)

theorem measurable_permWords (ρ : Equiv.Perm ℕ) :
    Measurable fun (z : ℕ → List Step) (i : ℕ) => z (ρ i) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (ρ i)

theorem perm_symmDiff_null (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (X : XDPKind) {H : ℕ → Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)} (hH : ∀ k, MeasurableSet (H k))
    (hnull : ∀ k, (μ.map Zs) (tailSet X H k ∆ tailSet X H 0) = 0) (ρ : FinPerm) :
    (μ.map Zs) (((fun (z : ℕ → List Step) (i : ℕ) => z (ρ.1 i)) ⁻¹' tailSet X H 0) ∆
      tailSet X H 0) = 0 := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  obtain ⟨N, hN⟩ := finPerm_fixes ρ
  have hZm0 : Measurable fun ζ : ℕ → Step => qZ ζ 1 :=
    measurable_to_countable' fun w => measurableSet_qZ_eq 1 w
  haveI : IsProbabilityMeasure (μ.map fun ζ : ℕ → Step => qZ ζ 1) :=
    (Measure.isProbabilityMeasure_map_iff hZm0.aemeasurable).2 inferInstance
  set P : (ℕ → List Step) → (ℕ → List Step) := fun z i => z (ρ.1 i) with hP
  have hPm : Measurable P := measurable_permWords ρ.1
  have hinv : ∀ T : Set (ℕ → List Step), MeasurableSet T → (μ.map Zs) (P ⁻¹' T) = (μ.map Zs) T := by
    intro T hT
    have h1 : (μ.map Zs).map P = μ.map Zs := by
      rw [map_Zs_eq W hμ]
      exact DirectedDistances.Probability.infinitePi_map_coordinatePerm _ ρ.1
    rw [← Measure.map_apply hPm hT, h1]
  have hbound : ∀ k, (μ.map Zs) ((P ⁻¹' tailSet X H 0) ∆ tailSet X H 0) ≤
      (μ.map Zs) {z | zMk z (k + 1) < N} := by
    intro k
    have hBm := measurableSet_tailSet X hH
    have e1 : (μ.map Zs) ((P ⁻¹' tailSet X H 0) ∆ (P ⁻¹' tailSet X H k)) = 0 := by
      rw [← Set.preimage_symmDiff, hinv _ ((hBm 0).symmDiff (hBm k)), symmDiff_comm]
      exact hnull k
    have e2 : (μ.map Zs) ((P ⁻¹' tailSet X H k) ∆ tailSet X H k) ≤
        (μ.map Zs) {z | zMk z (k + 1) < N} := by
      refine measure_mono fun z hz => ?_
      simp only [Set.mem_ofPred_eq]
      by_contra hlt
      push Not at hlt
      have := zPsi_perm X hN hlt
      have hiff : z ∈ P ⁻¹' tailSet X H k ↔ z ∈ tailSet X H k := by
        show zPsi X (k + 1) (fun i => z (ρ.1 i)) ∈ H k ↔ zPsi X (k + 1) z ∈ H k
        rw [this]
      simp only [Set.mem_symmDiff] at hz
      tauto
    calc (μ.map Zs) ((P ⁻¹' tailSet X H 0) ∆ tailSet X H 0)
        ≤ (μ.map Zs) ((P ⁻¹' tailSet X H 0) ∆ (P ⁻¹' tailSet X H k)) +
          (μ.map Zs) ((P ⁻¹' tailSet X H k) ∆ tailSet X H 0) := measure_symmDiff_le _ _ _
      _ ≤ 0 + ((μ.map Zs) ((P ⁻¹' tailSet X H k) ∆ tailSet X H k) +
          (μ.map Zs) (tailSet X H k ∆ tailSet X H 0)) := by
        gcongr
        · exact e1.le
        · exact measure_symmDiff_le _ _ _
      _ ≤ (μ.map Zs) {z | zMk z (k + 1) < N} := by
        rw [hnull k, zero_add, add_zero]; exact e2
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' (tendsto_measure_zMk_lt W hμ N) hbound)

/-- **Tail triviality** (`bg25:lem4.15#hewitt-savage`): the `μ`-completed tail `σ`-algebra
`⨅ k, F'_k` of the filtration `F_k` of `bg25:eq4.9` is trivial. -/
theorem tail_trivial (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (X : XDPKind)
    {E : Set (ℕ → Step)} (hE : MeasurableSet[⨅ k, qFiltN μ X k] E) : μ E = 0 ∨ μ E = 1 := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hEk : ∀ k, MeasurableSet[qFiltN μ X k] E := fun k => (iInf_le (qFiltN μ X) k) E hE
  choose H hHm hEH using fun k => tail_ae_eq X k (hEk k)
  have hBm := measurableSet_tailSet X hHm
  have hBE : ∀ k, E =ᵐ[μ] Zs ⁻¹' tailSet X H k := fun k => by
    refine (hEH k).trans ?_
    filter_upwards [ae_qPhi_eq_zPsi W hμ X] with ζ h
    simp only [Set.mem_preimage, tailSet, Set.mem_ofPred_eq, eq_iff_iff]
    rw [h (k + 1) (by omega)]
  have hnull : ∀ k, (μ.map Zs) (tailSet X H k ∆ tailSet X H 0) = 0 := fun k => by
    rw [Measure.map_apply measurable_Zs ((hBm k).symmDiff (hBm 0)), Set.preimage_symmDiff,
      measure_symmDiff_eq_zero_iff]
    exact (hBE k).symm.trans (hBE 0)
  have hperm := perm_symmDiff_null W hμ X hHm hnull
  -- the exactly invariant set
  set B0 := tailSet X H 0 with hB0
  set A : Set (ℕ → List Step) := ⋂ ρ : FinPerm, (fun z i => z (ρ.1 i)) ⁻¹' B0 with hA
  have hAm : MeasurableSet A :=
    MeasurableSet.iInter fun ρ => measurable_permWords ρ.1 (hBm 0)
  have hAinv : ∀ τ : Equiv.Perm ℕ, {i | τ i ≠ i}.Finite →
      (fun x (i : ℕ) => x (τ i)) ⁻¹' A = A := by
    intro τ hτ
    ext x
    simp only [hA, Set.mem_preimage, Set.mem_iInter]
    constructor
    · intro h ρ
      have := h (finPermMul ⟨τ⁻¹, (hτ.subset fun i hi => by
        simp only [Set.mem_ofPred_eq] at hi ⊢
        intro h'; exact hi (Equiv.Perm.inv_eq_iff_eq.2 h'.symm))⟩ ρ)
      simpa [finPermMul, Equiv.Perm.mul_apply] using this
    · intro h ρ
      have := h (finPermMul ⟨τ, hτ⟩ ρ)
      simpa [finPermMul, Equiv.Perm.mul_apply] using this
  have hAB : A =ᵐ[μ.map Zs] B0 := by
    have hae : ∀ᵐ x ∂(μ.map Zs), ∀ ρ : FinPerm, (fun i => x (ρ.1 i)) ∈ B0 ↔ x ∈ B0 := by
      refine ae_all_iff.2 fun ρ => ?_
      have := (measure_symmDiff_eq_zero_iff.1 (hperm ρ))
      exact Filter.eventuallyEq_set.1 this
    refine Filter.eventuallyEq_set.2 (hae.mono fun x hx => ?_)
    simp only [hA, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h
      have := h ⟨1, (Set.finite_empty).subset (by intro i hi; simp at hi)⟩
      simpa using this
    · intro h ρ
      exact (hx ρ).2 h
  have hHS := DirectedDistances.Probability.iid_sequence_hs_zero_one (Ω := ℕ → Step) (S := List Step) μ
    (μ.map fun ζ => qZ ζ 1) (fun n ζ => qZ ζ (n + 1))
    (fun n => measurable_to_countable' fun w => measurableSet_qZ_eq (n + 1) w)
    (quad_iIndepFun W hμ)
    (fun n => by
      refine Measure.ext fun S hS => ?_
      rw [Measure.map_apply (measurable_to_countable' fun w => measurableSet_qZ_eq (n + 1) w) hS,
        Measure.map_apply (measurable_to_countable' fun w => measurableSet_qZ_eq 1 w) hS]
      exact quad_Z_succ_mem W hμ n S)
    hAm hAinv
  have e1 : μ E = (μ.map Zs) B0 := by
    rw [Measure.map_apply measurable_Zs (hBm 0)]
    exact measure_congr (hBE 0)
  have e2 : μ (Zs ⁻¹' A) = (μ.map Zs) A := (Measure.map_apply measurable_Zs hAm).symm
  rw [e1, ← measure_congr hAB]
  rw [← e2]
  exact hHS

end Main

end BipolarBusemann.Internal.Quadrant

end
