module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# Strong Markov at a coordinate stopping time (packet B6a)

For a coordinate stopping time `τ` of the i.i.d. step sequence, finite almost surely:

* `measurable_shiftTau`: `ζ ↦ shiftN (τ ζ).toNat ζ` is measurable;
* `map_shiftN_tau`: it preserves `W.lawN` (`strongMarkov_inter` with `A = univ`);
* `ae_zero_of_ae_tau`: an almost sure property of `shiftN τ ζ` is an almost sure property of `ζ`,
  for an **arbitrary** (not necessarily measurable) property `P`.  The direction
  `(μ.map f) E ≤ μ (f⁻¹ E)` that one might hope for is false for non-measurable `E`; the proof uses
  the product structure: the prefix `ζ|[0,τ)` ranges over a countable set of cylinders of positive
  measure, and on each of them `ζ` is recovered from its shift.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory

theorem measurable_toNat_tau {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable fun ζ : ℕ → Step => (τ ζ).toNat := by
  have : Nonempty Step := ⟨Step.east⟩
  refine measurable_to_countable' fun n => ?_
  have : (fun ζ : ℕ → Step => (τ ζ).toNat) ⁻¹' {n} =
      (⋃ m : ℕ, {ζ | τ ζ = m} ∩ {_ζ | m = n}) ∪ ({ζ | τ ζ = ⊤} ∩ {_ζ | 0 = n}) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases ht : τ ζ = ⊤
      · right; refine ⟨ht, ?_⟩; rw [ht] at h; simpa using h
      · left
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
        exact ⟨m, hm.symm, by rw [← hm] at h; simpa using h⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨ht, rfl⟩)
      · rw [hm]; simp
      · rw [ht]; simp
  rw [this]
  refine (MeasurableSet.iUnion fun m => ?_).union ?_
  · by_cases h : m = n
    · simpa [h] using hτ.measurableSet_eq m
    · simp [h]
  · by_cases h : 0 = n
    · simpa [h] using hτ.measurableSet_top
    · simp [h]

theorem measurable_shiftTau {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable fun ζ : ℕ → Step => shiftN (τ ζ).toNat ζ := by
  have : Nonempty Step := ⟨Step.east⟩
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun s => ?_
  have : (fun ζ : ℕ → Step => shiftN (τ ζ).toNat ζ i) ⁻¹' {s} =
      ⋃ m : ℕ, {ζ | (τ ζ).toNat = m} ∩ {ζ | ζ (m + i) = s} := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, shiftN]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨m, hm, h⟩; rw [hm]; exact h
  rw [this]
  exact MeasurableSet.iUnion fun m =>
    ((measurable_toNat_tau hτ) (measurableSet_singleton m)).inter
      ((measurable_pi_apply (m + i)) (measurableSet_singleton s) :
        MeasurableSet ((fun f : ℕ → Step => f (m + i)) ⁻¹' {s}))

/-- **Strong Markov (law form)**: the walk shifted by an a.s. finite coordinate stopping time has the
law of the walk. -/
theorem map_shiftN_tau (W : Weights) {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (hfin : ∀ᵐ ζ ∂W.lawN, τ ζ ≠ ⊤) :
    W.lawN.map (fun ζ => shiftN (τ ζ).toNat ζ) = W.lawN := by
  have : Nonempty Step := ⟨Step.east⟩
  have : IsProbabilityMeasure W.lawN := inferInstanceAs (IsProbabilityMeasure (iidLaw W.nu))
  have hmeas := measurable_shiftTau hτ
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hmeas hB]
  have h1 := strongMarkov_inter W.nu (τ := τ) (A := Set.univ) (B := B)
    (fun n => by simpa using hτ n) hB
  have hne : W.lawN {ω | τ ω ≠ ⊤} = 1 := by
    have : W.lawN {ω | τ ω ≠ ⊤}ᶜ = 0 := hfin
    have h2 := prob_compl_eq_zero_iff (μ := W.lawN) (hτ.measurableSet_top.compl) |>.1 this
    exact h2
  have hc : W.lawN {ω | τ ω ≠ ⊤}ᶜ = 0 := hfin
  rw [← measure_inter_conull (s := (fun ζ : ℕ → Step => shiftN (τ ζ).toNat ζ) ⁻¹' B) hc]
  have e : (fun ζ : ℕ → Step => shiftN (τ ζ).toNat ζ) ⁻¹' B ∩ {ω | τ ω ≠ ⊤} =
      Set.univ ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B} := by
    ext ω; simp [and_comm]
  rw [e]
  change (iidLaw W.nu) _ = (iidLaw W.nu) B
  rw [h1]
  have : (iidLaw W.nu) (Set.univ ∩ {ω | τ ω ≠ ⊤}) = 1 := by
    rw [Set.univ_inter]; exact hne
  rw [this, one_mul]

/-- A cylinder `{ω | ω|[0,n) = f}`. -/
theorem depsBelow_prefix_cyl (n : ℕ) (f : Fin n → Step) :
    DepsBelow n (prefixFn n ⁻¹' {f} : Set (ℕ → Step)) := by
  intro ω ω' h
  have : prefixFn n ω = prefixFn n ω' := funext fun i => h i i.2
  simp [this]

theorem measurableSet_prefix_cyl (n : ℕ) (f : Fin n → Step) :
    MeasurableSet (prefixFn n ⁻¹' {f} : Set (ℕ → Step)) := by
  have hm : Measurable (prefixFn (α := Step) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  exact hm (measurableSet_singleton f)

/-- **Transfer of almost sure properties from the shifted walk** (for an arbitrary property `P`). -/
theorem ae_zero_of_ae_tau (W : Weights) {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (hfin : ∀ᵐ ζ ∂W.lawN, τ ζ ≠ ⊤) (P : (ℕ → Step) → Prop)
    (h : ∀ᵐ ζ ∂W.lawN, P (shiftN (τ ζ).toNat ζ)) : ∀ᵐ ζ ∂W.lawN, P ζ := by
  have : Nonempty Step := ⟨Step.east⟩
  have : IsProbabilityMeasure W.lawN := inferInstanceAs (IsProbabilityMeasure (iidLaw W.nu))
  rw [ae_iff] at h ⊢
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null h
  -- some `n` has `τ = n` with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, W.lawN {ω | τ ω = n} ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 : W.lawN {ω : ℕ → Step | τ ω ≠ ⊤} = 0 := by
      have : {ω : ℕ → Step | τ ω ≠ ⊤} = ⋃ m : ℕ, {ω | τ ω = m} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hω
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hω
          exact ⟨m, hm.symm⟩
        · rintro ⟨m, hm⟩; rw [hm]; exact ENat.natCast_ne_top m
      rw [this]
      exact measure_iUnion_null hno
    have h2 : W.lawN {ω : ℕ → Step | τ ω ≠ ⊤}ᶜ = 0 := hfin
    have := measure_union_null h1 h2
    rw [Set.union_compl_self, measure_univ] at this
    exact one_ne_zero this
  -- a cylinder of positive probability inside `{τ = n}`
  obtain ⟨f, hfA, hfpos⟩ : ∃ f : Fin n → Step,
      extendPrefix Step.east n f ∈ {ω : ℕ → Step | τ ω = n} ∧
        W.lawN (prefixFn n ⁻¹' {f}) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hn
    have hsub : {ω : ℕ → Step | τ ω = n} ⊆
        ⋃ f ∈ {f : Fin n → Step | extendPrefix Step.east n f ∈ {ω : ℕ → Step | τ ω = n}},
          (prefixFn n ⁻¹' {f} : Set (ℕ → Step)) := by
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨prefixFn n ω, ?_, rfl⟩
      have := (hτ n ω (extendPrefix Step.east n (prefixFn n ω))
        (fun i hi => by simp [extendPrefix, prefixFn, hi])).1 hω
      exact this
    refine measure_mono_null hsub (measure_biUnion_null_iff (Set.to_countable _) |>.2 ?_)
    intro f hf
    exact hno f hf
  -- the section map
  let g : (ℕ → Step) → (ℕ → Step) := fun ω' i => if hi : i < n then f ⟨i, hi⟩ else ω' (i - n)
  have hg : Measurable g := Measurable.of_eval fun i => by
    by_cases hi : i < n
    · simp only [g, hi, dite_true]; exact measurable_const
    · simp only [g, hi, dite_false]; exact measurable_pi_apply _
  have hg1 : ∀ ω', τ (g ω') = n := fun ω' =>
    (hτ n (g ω') (extendPrefix Step.east n f) (fun i hi => by simp [g, extendPrefix, hi])).2 hfA
  have hg2 : ∀ ω', shiftN n (g ω') = ω' := fun ω' => by
    funext i; simp [shiftN, g]
  have hg3 : ∀ ω : ℕ → Step, prefixFn n ω = f → g (shiftN n ω) = ω := fun ω hω => by
    funext i
    by_cases hi : i < n
    · simp only [g, hi, dite_true]
      have := congrFun hω ⟨i, hi⟩
      simpa [prefixFn] using this.symm
    · simp only [g, hi, dite_false, shiftN]
      congr 1; omega
  -- `E ⊆ g⁻¹ T`
  have hE : {ζ : ℕ → Step | ¬ P ζ} ⊆ g ⁻¹' T := by
    intro ω' hω'
    apply hST
    simp only [Set.mem_ofPred_eq]
    rw [hg1, ENat.toNat_natCast, hg2]
    exact hω'
  have hB : W.lawN (g ⁻¹' T) = 0 := by
    have h1 := prob_inter_shiftN W.nu (A := prefixFn n ⁻¹' {f}) (B := g ⁻¹' T)
      (depsBelow_prefix_cyl n f) (measurableSet_prefix_cyl n f) Step.east (hg hTm)
    have h2 : (prefixFn n ⁻¹' {f} : Set (ℕ → Step)) ∩ shiftN n ⁻¹' (g ⁻¹' T) ⊆ T := by
      rintro ω ⟨h1, h2⟩
      have := hg3 ω (by simpa using h1)
      simpa [this] using h2
    have h3 := measure_mono_null h2 hT0
    change (iidLaw W.nu) _ = 0 at h3
    rw [h1] at h3
    exact (mul_eq_zero.1 h3).resolve_left hfpos
  exact measure_mono_null hE hB

end BipolarBusemann.Internal.Section4

end
