module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Regeneration
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Density

/-!
# The Markov property of `P̂ₓ` at a deterministic time, in integral form (packet IP4)

For a function `g` of the first `m` coordinates and a measurable `H`,
`∫⁻ g · (H ∘ θ_m) dP̂ₓ = ∫⁻ g · (∫⁻ H dP̂_{x + L_m}) dP̂ₓ` (`lintegral_Phat_mul_shift`), and the
corresponding bound `P̂ₓ(E ∩ θ_m⁻¹ B) ≤ p` when `E` forces the level to be at least `x₀` and
`P̂_y(B) ≤ p` for `y ≥ x₀` (`Phat_inter_shift_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ} [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- The level `x + L_m(ω)` as a natural number (clamped at `0`). -/
def lev (lstep : α → ℤ) (x m : ℕ) (ω : ℕ → α) : ℕ := ((x : ℤ) + Lsum lstep m ω).toNat

theorem lev_congr {x m : ℕ} {ω ω' : ℕ → α} (h : ∀ i < m, ω i = ω' i) :
    lev lstep x m ω = lev lstep x m ω' := by
  unfold lev; rw [Lsum_congr le_rfl h]

theorem measurable_lev (x m : ℕ) : Measurable (lev lstep x m : (ℕ → α) → ℕ) := by
  unfold lev
  exact (measurable_of_countable (fun z : ℤ => ((x : ℤ) + z).toNat)).comp
    (measurable_Lsum lstep m : Measurable (Lsum lstep m : (ℕ → α) → ℤ))

/-- The restricted-and-shifted law. -/
theorem map_shift_restrict_cyl (x m : ℕ) (u : ℕ → α) :
    ((Phat q lstep x).restrict (cyl m u)).map (shiftN m) =
      Phat q lstep x (cyl m u) • Phat q lstep ((x : ℤ) + Lsum lstep m u).toNat := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (measurable_shiftN m) hB,
    Measure.restrict_apply ((measurable_shiftN m) hB), Measure.smul_apply, smul_eq_mul,
    Set.inter_comm, Phat_cyl_inter_shift x m u hB]

theorem lintegral_split_cylW [Nonempty α] (ν : Measure (ℕ → α)) (m : ℕ) (f : (ℕ → α) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂ν = ∑' w : Fin m → α, ∫⁻ ω in cylW w, f ω ∂ν := by
  conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← iUnion_cylW (α := α) m]
  exact lintegral_iUnion (fun w : Fin m → α => measurableSet_cylW w)
    (pairwise_disjoint_cylW (α := α) m) f

/-- **Markov property of `P̂ₓ` at time `m` (integral form).** -/
theorem lintegral_Phat_mul_shift (x m : ℕ) {g : (ℕ → α) → ℝ≥0∞} (hg : DepFun m g)
    {H : (ℕ → α) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, g ω * H (shiftN m ω) ∂(Phat q lstep x) =
      ∫⁻ ω, g ω * (∫⁻ ξ, H ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  rw [lintegral_split_cylW _ m, lintegral_split_cylW (Phat q lstep x) m
    (fun ω => g ω * (∫⁻ ξ, H ξ ∂(Phat q lstep (lev lstep x m ω))))]
  refine tsum_congr fun w => ?_
  set u : ℕ → α := extWord w with hu
  have hcyl : cylW w = cyl m u := by
    rw [← cylW_eq_cyl (n := m)]
    congr 1; funext i; exact (extWord_apply w i).symm
  have hgc : ∀ ω ∈ cylW w, g ω = g u := fun ω hω =>
    hg _ _ fun i hi => by
      have := hω ⟨i, hi⟩
      simpa [hu, extWord, hi] using this
  have hlc : ∀ ω ∈ cylW w, lev lstep x m ω = lev lstep x m u := fun ω hω =>
    lev_congr fun i hi => by
      have := hω ⟨i, hi⟩
      simpa [hu, extWord, hi] using this
  have hm := measurableSet_cylW (α := α) w
  have e1 : ∫⁻ ω in cylW w, g ω * H (shiftN m ω) ∂(Phat q lstep x) =
      ∫⁻ ω in cylW w, g u * H (shiftN m ω) ∂(Phat q lstep x) :=
    setLIntegral_congr_fun hm (fun ω hω => by simp only [hgc ω hω])
  have e2 : ∫⁻ ω in cylW w, g ω * (∫⁻ ξ, H ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x) =
      ∫⁻ ω in cylW w, g u * (∫⁻ ξ, H ξ ∂(Phat q lstep (lev lstep x m u))) ∂(Phat q lstep x) :=
    setLIntegral_congr_fun hm (fun ω hω => by simp only [hgc ω hω, hlc ω hω])
  rw [e1, e2, lintegral_const_mul (g u) (f := fun ω => H (shiftN m ω)) (hH.comp (measurable_shiftN m)), setLIntegral_const, hcyl]
  have h1 : ∫⁻ ω in cyl m u, H (shiftN m ω) ∂(Phat q lstep x) =
      Phat q lstep x (cyl m u) * ∫⁻ ξ, H ξ ∂(Phat q lstep (lev lstep x m u)) := by
    rw [← lintegral_map hH (measurable_shiftN m), map_shift_restrict_cyl, lintegral_smul_measure,
      smul_eq_mul]
    rfl
  rw [h1]
  ring

/-- `P̂ₓ(E ∩ θ_m⁻¹ B) ≤ p` if `E` depends on the first `m` steps and forces level `≥ x₀`, while
`P̂_y(B) ≤ p` for all `y ≥ x₀`. -/
theorem Phat_inter_shift_le (x m x₀ : ℕ) {E : Set (ℕ → α)} (hE : MeasurableSet E)
    (hdep : DepsBelow m E) (hlev : ∀ ω ∈ E, x₀ ≤ lev lstep x m ω) {B : Set (ℕ → α)}
    (hB : MeasurableSet B) {p : ℝ≥0∞} (hp : ∀ y, x₀ ≤ y → Phat q lstep y B ≤ p) :
    Phat q lstep x (E ∩ shiftN m ⁻¹' B) ≤ p := by
  have hdepf : DepFun m (E.indicator (fun _ => (1 : ℝ≥0∞))) := by
    intro ω ω' h
    by_cases h1 : ω ∈ E
    · simp [h1, (hdep ω ω' h).1 h1]
    · have : ω' ∉ E := fun h2 => h1 ((hdep ω ω' h).2 h2)
      simp [h1, this]
  have h := lintegral_Phat_mul_shift (q := q) (lstep := lstep) x m hdepf (H := B.indicator 1)
    (measurable_one.indicator hB)
  have e1 : ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * B.indicator 1 (shiftN m ω) ∂(Phat q lstep x)
      = Phat q lstep x (E ∩ shiftN m ⁻¹' B) := by
    rw [← lintegral_indicator_one ((hE.inter ((measurable_shiftN m) hB)))]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : ω ∈ E <;> by_cases h2 : shiftN m ω ∈ B <;> simp [h1, h2, Set.indicator]
  rw [e1] at h
  rw [h]
  calc ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (∫⁻ ξ, B.indicator 1 ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x)
      ≤ ∫⁻ ω, p ∂(Phat q lstep x) := by
        refine lintegral_mono fun ω => ?_
        by_cases h1 : ω ∈ E
        · simp only [h1, Set.indicator_of_mem, one_mul]
          rw [lintegral_indicator_one hB]
          exact hp _ (hlev ω h1)
        · simp [h1]
    _ = p := by simp

/-- **Markov property of `P̂ₓ` at time `m`, joint form** (`ℝ≥0∞`-valued). -/
theorem lintegral_Phat_shift_joint (x m : ℕ) {Φ : (ℕ → α) → (ℕ → α) → ℝ≥0∞}
    (hΦ : ∀ ω, Measurable (Φ ω))
    (hdep : ∀ ω ω' : ℕ → α, (∀ i < m, ω i = ω' i) → ∀ ξ, Φ ω ξ = Φ ω' ξ) :
    ∫⁻ ω, Φ ω (shiftN m ω) ∂(Phat q lstep x) =
      ∫⁻ ω, (∫⁻ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  rw [lintegral_split_cylW _ m, lintegral_split_cylW (Phat q lstep x) m
    (fun ω => ∫⁻ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω)))]
  refine tsum_congr fun w => ?_
  set u : ℕ → α := extWord w with hu
  have hcyl : cylW w = cyl m u := by
    rw [← cylW_eq_cyl (n := m)]
    congr 1; funext i; exact (extWord_apply w i).symm
  have hgc : ∀ ω ∈ cylW w, ∀ ξ, Φ ω ξ = Φ u ξ := fun ω hω ξ =>
    hdep _ _ (fun i hi => by
      have := hω ⟨i, hi⟩
      simpa [hu, extWord, hi] using this) ξ
  have hlc : ∀ ω ∈ cylW w, lev lstep x m ω = lev lstep x m u := fun ω hω =>
    lev_congr fun i hi => by
      have := hω ⟨i, hi⟩
      simpa [hu, extWord, hi] using this
  have hm := measurableSet_cylW (α := α) w
  have e1 : ∫⁻ ω in cylW w, Φ ω (shiftN m ω) ∂(Phat q lstep x) =
      ∫⁻ ω in cylW w, Φ u (shiftN m ω) ∂(Phat q lstep x) :=
    setLIntegral_congr_fun hm (fun ω hω => by simp only [hgc ω hω])
  have e2 : ∫⁻ ω in cylW w, (∫⁻ ξ, Φ ω ξ ∂(Phat q lstep (lev lstep x m ω))) ∂(Phat q lstep x) =
      ∫⁻ ω in cylW w, (∫⁻ ξ, Φ u ξ ∂(Phat q lstep (lev lstep x m u))) ∂(Phat q lstep x) :=
    setLIntegral_congr_fun hm (fun ω hω => by
      simp only [hlc ω hω]
      exact lintegral_congr fun ξ => hgc ω hω ξ)
  rw [e1, e2, setLIntegral_const, hcyl]
  rw [← lintegral_map (hΦ u) (measurable_shiftN m), map_shift_restrict_cyl, lintegral_smul_measure,
    smul_eq_mul]
  rw [mul_comm]
  rfl

end BipolarBusemann.Infrastructure.Walk.CondWalk
