/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Basic

/-!
# Wald's identities at bounded stopping times (FL2)

For the walk `S_n = ω 0 + ⋯ + ω (n-1)` on `iidLaw p` and an `ℕ∞`-valued coordinate stopping time `τ`
bounded by `N`: `E S_τ = 0` and `E S_τ² = σ² E τ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

/-- A function of the first `j` coordinates is measurable. -/
theorem measurable_of_depsBelow (j : ℕ) {α : Type*} [MeasurableSpace α] {f : (ℕ → ℤ) → α}
    (hf : ∀ ω ω' : ℕ → ℤ, (∀ i < j, ω i = ω' i) → f ω = f ω') : Measurable f := by
  have hfe : f = (f ∘ extendPrefix 0 j) ∘ prefixFn j := by
    funext ω
    exact hf _ _ fun i hi => by simp [extendPrefix, prefixFn, hi]
  rw [hfe]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

section Independence

variable [IsProbabilityMeasure p]

theorem indepFun_prefix_coord (j : ℕ) :
    IndepFun (prefixFn (α := ℤ) j) (fun ω : ℕ → ℤ => ω j) (iidLaw p) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hA : DepsBelow j (prefixFn (α := ℤ) j ⁻¹' s) := by
    intro ω ω' h
    have : prefixFn (α := ℤ) j ω = prefixFn j ω' := funext fun i => h i i.2
    simp [this]
  have hAm : MeasurableSet (prefixFn (α := ℤ) j ⁻¹' s) :=
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ) : Measurable (prefixFn (α := ℤ) j)) hs
  have hB : MeasurableSet {ω : ℕ → ℤ | ω 0 ∈ t} := (measurable_pi_apply 0) ht
  have key := prob_inter_shiftN p hA hAm 0 hB
  have e1 : (fun ω : ℕ → ℤ => ω j) ⁻¹' t = shiftN j ⁻¹' {ω : ℕ → ℤ | ω 0 ∈ t} := by
    ext ω; simp [shiftN]
  rw [e1, key, (measurePreserving_shiftN p j).measure_preimage hB.nullMeasurableSet]

/-- Integral of a function of the first `j` coordinates times a function of the `j`-th. -/
theorem integral_depsBelow_mul (j : ℕ) {f : (ℕ → ℤ) → ℝ}
    (hf : ∀ ω ω' : ℕ → ℤ, (∀ i < j, ω i = ω' i) → f ω = f ω') (g : ℤ → ℝ) :
    ∫ ω, f ω * g (ω j) ∂(iidLaw p) = (∫ ω, f ω ∂(iidLaw p)) * ∫ a, g a ∂p := by
  have hfe : f = (f ∘ extendPrefix 0 j) ∘ prefixFn j := by
    funext ω
    exact hf _ _ fun i hi => by simp [extendPrefix, prefixFn, hi]
  have hind := (indepFun_prefix_coord (p := p) j).comp (φ := f ∘ extendPrefix 0 j) (ψ := g)
    (measurable_of_countable _) (measurable_of_countable _)
  have hfm : Measurable f := measurable_of_depsBelow j hf
  have := hind.integral_fun_mul_eq_mul_integral (by rw [← hfe]; exact hfm.aestronglyMeasurable)
    ((measurable_of_countable g).comp (measurable_pi_apply j)).aestronglyMeasurable
  have e2 : ∫ ω, g (ω j) ∂(iidLaw p) = ∫ a, g a ∂p :=
    by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).map_eq
    rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
    rw [this]
  rw [← e2]
  have hfe' : ∀ ω, f (extendPrefix 0 j (prefixFn j ω)) = f ω := fun ω => (congrFun hfe ω).symm
  simpa only [Function.comp_def, hfe'] using this

end Independence

section Wald

variable [h : SkipFreeStepLaw p]

/-- The indicator `1{i < τ}` of a coordinate stopping time depends only on the first `i` coordinates. -/
theorem lt_congr_of_isCoordStoppingTime {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ)
    {ω ω' : ℕ → ℤ} (hω : ∀ k < i, ω k = ω' k) : (i : ℕ∞) < τ ω ↔ (i : ℕ∞) < τ ω' := by
  have key : ∀ {ω ω' : ℕ → ℤ}, (∀ k < i, ω k = ω' k) → τ ω ≤ i → τ ω' ≤ i := by
    intro ω ω' hω hle
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, m ≤ i ∧ τ ω = m := by
      have : τ ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 this
      exact ⟨m, by exact_mod_cast (hm ▸ hle), hm.symm⟩
    have := (hτ m ω ω' (fun k hk => hω k (by omega))).1 hm'
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; exact_mod_cast hm
  rw [← not_le, ← not_le]
  exact not_congr ⟨key hω, key fun k hk => (hω k hk).symm⟩

/-- `1{i < τ}`. -/
def stopInd (τ : (ℕ → ℤ) → ℕ∞) (i : ℕ) (ω : ℕ → ℤ) : ℝ := if (i : ℕ∞) < τ ω then 1 else 0

theorem stopInd_dep {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ) :
    ∀ ω ω' : ℕ → ℤ, (∀ k < i, ω k = ω' k) → stopInd τ i ω = stopInd τ i ω' := by
  intro ω ω' hω
  unfold stopInd
  simp only [lt_congr_of_isCoordStoppingTime hτ i hω]

theorem stopInd_nonneg (τ : (ℕ → ℤ) → ℕ∞) (i : ℕ) (ω : ℕ → ℤ) : 0 ≤ stopInd τ i ω := by
  unfold stopInd; split_ifs <;> norm_num

theorem stopInd_le_one (τ : (ℕ → ℤ) → ℕ∞) (i : ℕ) (ω : ℕ → ℤ) : stopInd τ i ω ≤ 1 := by
  unfold stopInd; split_ifs <;> norm_num

theorem stopInd_mul_self (τ : (ℕ → ℤ) → ℕ∞) (i : ℕ) (ω : ℕ → ℤ) :
    stopInd τ i ω * stopInd τ i ω = stopInd τ i ω := by
  unfold stopInd; split_ifs <;> norm_num

theorem stopInd_eq_of_eq {τ : (ℕ → ℤ) → ℕ∞} {ω : ℕ → ℤ} {t : ℕ} (ht : τ ω = t) (i : ℕ) :
    stopInd τ i ω = if i < t then 1 else 0 := by
  unfold stopInd
  rw [ht]
  simp only [Nat.cast_lt]

theorem sum_stopInd {τ : (ℕ → ℤ) → ℕ∞} {N : ℕ} (hN : ∀ ω, τ ω ≤ N) (ω : ℕ → ℤ) :
    ∑ i ∈ Finset.range N, stopInd τ i ω = ((τ ω).toNat : ℝ) := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) (hN ω))
  have htN : t ≤ N := by exact_mod_cast (ht ▸ hN ω)
  have e : ∑ i ∈ Finset.range N, stopInd τ i ω = ∑ i ∈ Finset.range N, (if i < t then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i _ => stopInd_eq_of_eq ht.symm i
  rw [e, ← Finset.sum_range_add_sum_Ico _ htN, ← ht, ENat.toNat_natCast]
  have h1 : ∑ i ∈ Finset.range t, (if i < t then (1 : ℝ) else 0) = t :=
    (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i hi => by
      simp [Finset.mem_range.1 hi]).trans (by simp)
  have h2 : ∑ i ∈ Finset.Ico t N, (if i < t then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_Ico.1 hi).1]
  rw [h1, h2, add_zero]

theorem walkSum_stop {τ : (ℕ → ℤ) → ℕ∞} {N : ℕ} (hN : ∀ ω, τ ω ≤ N) (ω : ℕ → ℤ) :
    (walkSum (τ ω).toNat ω : ℝ) = ∑ i ∈ Finset.range N, stopInd τ i ω * (ω i : ℝ) := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) (hN ω))
  have htN : t ≤ N := by exact_mod_cast (ht ▸ hN ω)
  have e : ∑ i ∈ Finset.range N, stopInd τ i ω * (ω i : ℝ) =
      ∑ i ∈ Finset.range N, (if i < t then (1 : ℝ) else 0) * (ω i : ℝ) :=
    Finset.sum_congr rfl fun i _ => by rw [stopInd_eq_of_eq ht.symm]
  rw [e, ← Finset.sum_range_add_sum_Ico _ htN, ← ht, ENat.toNat_natCast]
  have h1 : ∑ i ∈ Finset.range t, (if i < t then (1 : ℝ) else 0) * (ω i : ℝ) =
      ∑ i ∈ Finset.range t, (ω i : ℝ) :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
  have h2 : ∑ i ∈ Finset.Ico t N, (if i < t then (1 : ℝ) else 0) * (ω i : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_Ico.1 hi).1]
  rw [h1, h2, add_zero]
  simp [walkSum]

theorem integrable_coord : ∀ j : ℕ, Integrable (fun ω : ℕ → ℤ => (ω j : ℝ)) (iidLaw p) := fun j =>
  (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).integrable_comp_of_integrable
    (g := fun a : ℤ => (a : ℝ)) SkipFreeStepLaw.integrable_id

theorem integrable_coord_sq : ∀ j : ℕ, Integrable (fun ω : ℕ → ℤ => (ω j : ℝ) ^ 2) (iidLaw p) :=
  fun j => (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).integrable_comp_of_integrable
    (g := fun a : ℤ => (a : ℝ) ^ 2) h.integrable_sq

theorem measurable_stopInd {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ) :
    Measurable (stopInd τ i) :=
  measurable_of_depsBelow i (stopInd_dep hτ i)

theorem integral_stopInd_mul_coord {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ) :
    ∫ ω, stopInd τ i ω * (ω i : ℝ) ∂(iidLaw p) = 0 := by
  rw [integral_depsBelow_mul i (stopInd_dep hτ i) (fun a : ℤ => (a : ℝ)), h.integral_id, mul_zero]

theorem integrable_stopInd_mul_coord {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ) :
    Integrable (fun ω => stopInd τ i ω * (ω i : ℝ)) (iidLaw p) := by
  refine (integrable_coord i).norm.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((measurable_stopInd hτ i).mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (stopInd_nonneg _ _ _)]
    calc stopInd τ i ω * ‖(ω i : ℝ)‖ ≤ 1 * ‖(ω i : ℝ)‖ :=
          mul_le_mul_of_nonneg_right (stopInd_le_one _ _ _) (norm_nonneg _)
      _ = ‖(ω i : ℝ)‖ := one_mul _

/-- **Wald I** at a bounded stopping time: `E S_τ = 0`. -/
theorem wald_integral {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) {N : ℕ}
    (hN : ∀ ω, τ ω ≤ N) : ∫ ω, (walkSum (τ ω).toNat ω : ℝ) ∂(iidLaw p) = 0 := by
  simp_rw [walkSum_stop hN]
  rw [integral_finsetSum _ fun i _ => integrable_stopInd_mul_coord hτ i]
  exact Finset.sum_eq_zero fun i _ => integral_stopInd_mul_coord hτ i

theorem integrable_stopInd_mul_coord_mul {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (i j : ℕ) : Integrable (fun ω => (stopInd τ i ω * (ω i : ℝ)) * (stopInd τ j ω * (ω j : ℝ)))
      (iidLaw p) := by
  have hi := integrable_coord_sq (p := p) i
  have hj := integrable_coord_sq (p := p) j
  refine ((hi.add hj).div_const 2).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (((measurable_stopInd hτ i).mul (by fun_prop)).mul
      ((measurable_stopInd hτ j).mul (by fun_prop))).aestronglyMeasurable
  · simp only [norm_mul, Pi.add_apply, Real.norm_of_nonneg (stopInd_nonneg _ _ _)]
    have h1 := stopInd_le_one τ i ω
    have h2 := stopInd_le_one τ j ω
    have h1' := stopInd_nonneg τ i ω
    have h2' := stopInd_nonneg τ j ω
    have : ‖(ω i : ℝ)‖ * ‖(ω j : ℝ)‖ ≤ ((ω i : ℝ) ^ 2 + (ω j : ℝ) ^ 2) / 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs (ω i : ℝ), sq_abs (ω j : ℝ), sq_nonneg (|(ω i : ℝ)| - |(ω j : ℝ)|)]
    calc stopInd τ i ω * ‖(ω i : ℝ)‖ * (stopInd τ j ω * ‖(ω j : ℝ)‖)
        = (stopInd τ i ω * stopInd τ j ω) * (‖(ω i : ℝ)‖ * ‖(ω j : ℝ)‖) := by ring
      _ ≤ 1 * (‖(ω i : ℝ)‖ * ‖(ω j : ℝ)‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ ≤ _ := by rw [one_mul]; exact this

theorem integral_cross {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) {i j : ℕ} (hij : i < j) :
    ∫ ω, (stopInd τ i ω * (ω i : ℝ)) * (stopInd τ j ω * (ω j : ℝ)) ∂(iidLaw p) = 0 := by
  have := integral_depsBelow_mul (p := p) j
    (f := fun ω => stopInd τ i ω * (ω i : ℝ) * stopInd τ j ω) ?_ (fun a : ℤ => (a : ℝ))
  · simp only [h.integral_id, mul_zero] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; ring
  · intro ω ω' hω
    rw [stopInd_dep hτ i ω ω' fun k hk => hω k (by omega), stopInd_dep hτ j ω ω' hω,
      hω i hij]

theorem integral_diag {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (i : ℕ) :
    ∫ ω, (stopInd τ i ω * (ω i : ℝ)) * (stopInd τ i ω * (ω i : ℝ)) ∂(iidLaw p) =
      stepVar p * ∫ ω, stopInd τ i ω ∂(iidLaw p) := by
  have := integral_depsBelow_mul (p := p) i (stopInd_dep hτ i) (fun a : ℤ => (a : ℝ) ^ 2)
  unfold stepVar
  rw [mul_comm (∫ a : ℤ, ((a : ℝ)) ^ 2 ∂p) (∫ ω, stopInd τ i ω ∂(iidLaw p)), ← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  calc _ = (stopInd τ i ω * stopInd τ i ω) * (ω i : ℝ) ^ 2 := by ring
    _ = _ := by rw [stopInd_mul_self]

theorem integral_stopInd_sum {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) {N : ℕ}
    (hN : ∀ ω, τ ω ≤ N) :
    ∑ i ∈ Finset.range N, ∫ ω, stopInd τ i ω ∂(iidLaw p) =
      ∫ ω, ((τ ω).toNat : ℝ) ∂(iidLaw p) := by
  have hint : ∀ i, Integrable (stopInd τ i) (iidLaw p) := fun i =>
    (integrable_const (1 : ℝ)).mono' (measurable_stopInd hτ i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (stopInd_nonneg _ _ _)]; exact stopInd_le_one _ _ _)
  rw [← integral_finsetSum _ fun i _ => hint i]
  simp_rw [sum_stopInd hN]

/-- **Wald II** at a bounded stopping time: `E S_τ² = σ² E τ`. -/
theorem wald_sq_integral {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) {N : ℕ}
    (hN : ∀ ω, τ ω ≤ N) :
    ∫ ω, (walkSum (τ ω).toNat ω : ℝ) ^ 2 ∂(iidLaw p) =
      stepVar p * ∫ ω, ((τ ω).toNat : ℝ) ∂(iidLaw p) := by
  have e : ∀ ω, (walkSum (τ ω).toNat ω : ℝ) ^ 2 = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (stopInd τ i ω * (ω i : ℝ)) * (stopInd τ j ω * (ω j : ℝ)) := fun ω => by
    rw [walkSum_stop hN, sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_stopInd_mul_coord_mul hτ i j]
  have : ∀ i ∈ Finset.range N, ∫ ω, ∑ j ∈ Finset.range N,
      (stopInd τ i ω * (ω i : ℝ)) * (stopInd τ j ω * (ω j : ℝ)) ∂(iidLaw p) =
      stepVar p * ∫ ω, stopInd τ i ω ∂(iidLaw p) := by
    intro i hi
    rw [integral_finsetSum _ fun j _ => integrable_stopInd_mul_coord_mul hτ i j]
    rw [Finset.sum_eq_single i]
    · exact integral_diag hτ i
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hlt
      · have := integral_cross (p := p) hτ hlt
        rw [← this]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only; ring
      · exact integral_cross hτ hlt
    · intro hi'; exact absurd hi hi'
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, integral_stopInd_sum hτ hN]

end Wald


end BipolarBusemann.Infrastructure.Walk.Fluct
