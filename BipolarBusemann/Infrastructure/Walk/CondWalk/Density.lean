/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Unique
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov

/-!
# `P̂ₓ` as a density against the i.i.d. law on the first `n` coordinates (HT2, K5; tool for HT3)

For `μ = iidLaw q` and a function `H` of the first `n` coordinates,
`∫⁻ H dP̂ₓ = ∫⁻ H · Dₙˣ dμ` with `Dₙˣ = U(x + L_n)/U(x) · 1{x + L_j ≥ 0, j ≤ n}`
(`lintegral_Phat_eq`).  Consequently `P̂ₓ(A) = ∫⁻_A Dₙˣ dμ` for events `A` of the first `n`
coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- A function of the first `n` coordinates. -/
def DepFun (n : ℕ) (H : (ℕ → α) → ℝ≥0∞) : Prop :=
  ∀ ω ω' : ℕ → α, (∀ i < n, ω i = ω' i) → H ω = H ω'

theorem measurableSet_cylW {n : ℕ} (w : Fin n → α) : MeasurableSet (cylW w) := by
  have : cylW w = ⋂ i : Fin n, {ω : ℕ → α | ω i = w i} := by ext ω; simp [cylW]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (X := fun _ : ℕ => α) (i : ℕ)) (measurableSet_singleton (w i))

theorem iUnion_cylW (n : ℕ) : (⋃ w : Fin n → α, cylW w) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i => ω i, fun i => rfl⟩

theorem pairwise_disjoint_cylW (n : ℕ) : Pairwise (Function.onFun Disjoint (cylW (α := α) (n := n))) := by
  intro w w' hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h h'
  exact hne (funext fun i => (h i).symm.trans (h' i))

/-- A lintegral of a function of the first `n` coordinates is a sum over word cylinders. -/
theorem lintegral_eq_tsum_cylW [Nonempty α] (ν : Measure (ℕ → α)) {n : ℕ}
    {H : (ℕ → α) → ℝ≥0∞} (hH : DepFun n H) :
    ∫⁻ ω, H ω ∂ν = ∑' w : Fin n → α, H (extWord w) * ν (cylW w) := by
  conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← iUnion_cylW n]
  rw [lintegral_iUnion (fun w => measurableSet_cylW w) (pairwise_disjoint_cylW n)]
  refine tsum_congr fun w => ?_
  rw [setLIntegral_congr_fun (measurableSet_cylW w) (g := fun _ => H (extWord w))]
  · rw [setLIntegral_const]
  · intro ω hω
    exact hH _ _ fun i hi => by
      have := hω ⟨i, hi⟩
      simpa [extWord, hi] using this

theorem iidLaw_cyl (q : Measure α) [IsProbabilityMeasure q] (n : ℕ) (u : ℕ → α) :
    iidLaw q (cyl n u) = ∏ i ∈ range n, q {u i} := by
  have : cyl n u = Set.pi (↑(range n)) (fun i => {u i}) := by
    ext ω; simp [cyl, Set.mem_pi]
  rw [this, iidLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]

variable {q : Measure α} {lstep : α → ℤ}

theorem Lsum_congr {n j : ℕ} (hj : j ≤ n) {ω ω' : ℕ → α} (h : ∀ i < n, ω i = ω' i) :
    Lsum lstep j ω = Lsum lstep j ω' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.1 hi; omega)]

/-- The density `Dₙˣ = U(x + L_n)/U(x) · 1{x + L_j ≥ 0, j ≤ n}` of `P̂ₓ` against `iidLaw q`. -/
def dens (q : Measure α) (lstep : α → ℤ) (x n : ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  if ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j ω then
    ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n ω).toNat /
      renewalU (q.map lstep) x)
  else 0

theorem depFun_dens (x n : ℕ) : DepFun n (dens q lstep x n) := by
  intro ω ω' h
  unfold dens
  have h1 : ∀ j ≤ n, Lsum lstep j ω = Lsum lstep j ω' := fun j hj => Lsum_congr hj h
  simp only [h1 n le_rfl]
  congr 2
  apply propext
  exact forall_congr' fun j => imp_congr_right fun hj => by rw [h1 j hj]

theorem DepFun.mul {n : ℕ} {H G : (ℕ → α) → ℝ≥0∞} (hH : DepFun n H) (hG : DepFun n G) :
    DepFun n (fun ω => H ω * G ω) := fun ω ω' h => by
  show H ω * G ω = H ω' * G ω'
  rw [hH ω ω' h, hG ω ω' h]

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem Phat_cyl_eq_mul (x n : ℕ) (u : ℕ → α) :
    Phat q lstep x (cyl n u) = iidLaw q (cyl n u) * dens q lstep x n u := by
  rw [Phat_cyl, iidLaw_cyl]; rfl

/-- **K5 (general form).** For `H` depending on the first `n` coordinates,
`∫⁻ H dP̂ₓ = ∫⁻ H · Dₙˣ d(iidLaw q)`. -/
theorem lintegral_Phat_eq (x n : ℕ) {H : (ℕ → α) → ℝ≥0∞} (hH : DepFun n H) :
    ∫⁻ ω, H ω ∂(Phat q lstep x) = ∫⁻ ω, H ω * dens q lstep x n ω ∂(iidLaw q) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure q
  rw [lintegral_eq_tsum_cylW _ hH, lintegral_eq_tsum_cylW _ (hH.mul (depFun_dens x n))]
  refine tsum_congr fun w => ?_
  have e : cylW w = cyl n (extWord w) := by
    rw [← cylW_eq_cyl (n := n)]
    congr 1; funext i; exact (extWord_apply w i).symm
  rw [e, Phat_cyl_eq_mul]; ring

/-- `P̂ₓ(A) = ∫⁻_A Dₙˣ d(iidLaw q)` for a measurable event `A` of the first `n` coordinates. -/
theorem Phat_apply_eq (x n : ℕ) {A : Set (ℕ → α)} (hA : MeasurableSet A) (hdep : DepsBelow n A) :
    Phat q lstep x A = ∫⁻ ω in A, dens q lstep x n ω ∂(iidLaw q) := by
  have hd : DepFun n (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
    intro ω ω' h
    by_cases h1 : ω ∈ A
    · simp [h1, (hdep ω ω' h).1 h1]
    · have : ω' ∉ A := fun h2 => h1 ((hdep ω ω' h).2 h2)
      simp [h1, this]
  have := lintegral_Phat_eq (q := q) (lstep := lstep) x n hd
  rw [lintegral_indicator_const hA, one_mul] at this
  rw [this, ← lintegral_indicator hA]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ A <;> simp [h]

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
