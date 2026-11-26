/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Kernel
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# The `h`-transformed walk `P̂ₓ` and its prefix densities (HT1a, HT1b)

`Phat q lstep x` is the law on `ℕ → α` of the step sequence of the Markov chain whose step at time
`n` is drawn from `qHat q lstep (level)`, `level = x + ∑_{i<n} lstep (ω i)`; it is built with the
Ionescu-Tulcea construction `Kernel.trajMeasure`.  We prove the prefix density (3.4)

`P̂ₓ[ω_i = u_i, i < n] = (∏_{i<n} q{u_i}) · U(x + L_n) / U(x) · 1{x + L_j ≥ 0, j ≤ n}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  (q : Measure α) (lstep : α → ℤ)

/-- The partial sums `L_n(u) = ∑_{i<n} lstep (u i)`. -/
def Lsum (n : ℕ) (u : ℕ → α) : ℤ := ∑ i ∈ range n, lstep (u i)

/-- The cylinder `{ω | ω i = u i for i < n}`. -/
def cyl (n : ℕ) (u : ℕ → α) : Set (ℕ → α) := {ω | ∀ i < n, ω i = u i}

/-- The prefix density `(∏_{i<n} q{u_i}) · U(x + L_n) / U(x) · 1{x + L_j ≥ 0 for j ≤ n}`. -/
def prefixDens (x n : ℕ) (u : ℕ → α) : ℝ≥0∞ :=
  (∏ i ∈ range n, q {u i}) *
    if ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j u then
      ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat /
        renewalU (q.map lstep) x)
    else 0

variable {q lstep}

section

variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

/-- The kernel driving step `n + 1` given the history `h` of the steps `0, …, n`. -/
def stepKernel (q : Measure α) (lstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (x n : ℕ) :
    Kernel (Π _ : Iic n, α) α :=
  Kernel.ofFunOfCountable fun h => qHat q lstep (x + ∑ i, lstep (h i)).toNat

instance (x n : ℕ) : IsMarkovKernel (stepKernel q lstep x n) :=
  ⟨fun h => by
    show IsProbabilityMeasure (qHat q lstep (x + ∑ i, lstep (h i)).toNat)
    infer_instance⟩

/-- **HT1a.** The law `P̂ₓ` on `ℕ → α` of the step sequence of the `h`-transformed walk started at
level `x`: first step from `qHat x`, then the Markov kernels `stepKernel`. -/
def Phat (q : Measure α) (lstep : α → ℤ) [IsProbabilityMeasure q]
    [SkipFreeStepLaw (q.map lstep)] (x : ℕ) : Measure (ℕ → α) :=
  Kernel.trajMeasure (X := fun _ : ℕ => α) (qHat q lstep x) (stepKernel q lstep x)

instance (x : ℕ) : IsProbabilityMeasure (Phat q lstep x) := by
  unfold Phat; infer_instance

/-- The history of the first `n + 1` steps of `u`. -/
def hist (n : ℕ) (u : ℕ → α) : Π _ : Iic n, α := fun i => u i

theorem cyl_succ_eq (n : ℕ) (u : ℕ → α) :
    cyl (n + 1) u = frestrictLe (π := fun _ : ℕ => α) n ⁻¹' {hist n u} := by
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hist]
  constructor
  · intro h; funext i; exact h i (Nat.lt_succ_of_le (mem_Iic.1 i.2))
  · intro h i hi
    exact congrFun h ⟨i, mem_Iic.2 (Nat.le_of_lt_succ hi)⟩

theorem cyl_succ_succ_eq (n : ℕ) (u : ℕ → α) :
    cyl (n + 2) u = (fun ω : ℕ → α => (frestrictLe (π := fun _ : ℕ => α) n ω, ω (n + 1))) ⁻¹'
      ({hist n u} ×ˢ {u (n + 1)}) := by
  ext ω
  have : ω ∈ cyl (n + 2) u ↔ ω ∈ cyl (n + 1) u ∧ ω (n + 1) = u (n + 1) := by
    simp only [cyl, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨fun i hi => h i (by omega), h (n + 1) (by omega)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · subst h; exact h2
  rw [this, cyl_succ_eq]
  simp [Set.mem_prod]

theorem measurable_frestrictLe' (n : ℕ) : Measurable (frestrictLe (π := fun _ : ℕ => α) n) :=
  measurable_frestrictLe n

theorem sum_Iic_hist (n : ℕ) (u : ℕ → α) :
    ∑ i : Iic n, lstep (hist n u i) = Lsum lstep (n + 1) u := by
  simp only [hist, Lsum]
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Iic n) (fun i => lstep (u i))

theorem map_frestrictLe_zero (x : ℕ) :
    (Phat q lstep x).map (frestrictLe (π := fun _ : ℕ => α) 0) =
      (qHat q lstep x).map (MeasurableEquiv.piUnique (fun _ : Iic 0 => α)).symm := by
  unfold Phat Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe' 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self]
  simp

/-- Mass of a one-step cylinder. -/
theorem Phat_cyl_one (x : ℕ) (u : ℕ → α) : Phat q lstep x (cyl 1 u) = qHat q lstep x {u 0} := by
  rw [cyl_succ_eq, ← Measure.map_apply (measurable_frestrictLe' 0) (measurableSet_singleton _),
    map_frestrictLe_zero, Measure.map_apply (MeasurableEquiv.measurable _)
      (measurableSet_singleton _)]
  congr 1
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hist]
  constructor
  · intro h
    have := congrFun h ⟨0, by simp⟩
    simpa [MeasurableEquiv.piUnique, hist] using this
  · intro h
    funext i
    have : i = ⟨0, by simp⟩ := Subsingleton.elim _ _
    subst this
    simpa [MeasurableEquiv.piUnique, hist] using h

/-- One more step of a cylinder: the Markov property. -/
theorem Phat_cyl_succ_succ (x n : ℕ) (u : ℕ → α) :
    Phat q lstep x (cyl (n + 2) u) =
      Phat q lstep x (cyl (n + 1) u) *
        qHat q lstep ((x : ℤ) + Lsum lstep (n + 1) u).toNat {u (n + 1)} := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => α) (μ₀ := qHat q lstep x) (κ := stepKernel q lstep x) (a := n)
  have hm : Measurable fun ω : ℕ → α => (frestrictLe (π := fun _ : ℕ => α) n ω, ω (n + 1)) :=
    (measurable_frestrictLe' n).prodMk (measurable_pi_apply _)
  have h1 := congrArg (fun m => m (({hist n u} : Set (Π _ : Iic n, α)) ×ˢ {u (n + 1)})) key
  rw [Measure.map_apply hm ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Measure.map_apply (measurable_frestrictLe' n) (measurableSet_singleton _)]
    at h1
  have e2 : Phat q lstep x (cyl (n + 2) u) = Kernel.trajMeasure (X := fun _ : ℕ => α)
      (qHat q lstep x) (stepKernel q lstep x)
        ((fun ω : ℕ → α => (frestrictLe (π := fun _ : ℕ => α) n ω, ω (n + 1))) ⁻¹'
          ({hist n u} ×ˢ {u (n + 1)})) := by
    rw [cyl_succ_succ_eq]; rfl
  have e1 : Phat q lstep x (cyl (n + 1) u) = Kernel.trajMeasure (X := fun _ : ℕ => α)
      (qHat q lstep x) (stepKernel q lstep x)
        (frestrictLe (π := fun _ : ℕ => α) n ⁻¹' {hist n u}) := by
    rw [cyl_succ_eq]; rfl
  rw [e2, e1, ← h1, mul_comm]
  congr 2
  show qHat q lstep (x + ∑ i, lstep (hist n u i)).toNat = _
  rw [sum_Iic_hist]

theorem Lsum_succ (n : ℕ) (u : ℕ → α) : Lsum lstep (n + 1) u = Lsum lstep n u + lstep (u n) := by
  simp [Lsum, Finset.sum_range_succ]

theorem prefixDens_zero (x : ℕ) (u : ℕ → α) : prefixDens q lstep x 0 u = 1 := by
  have hU := one_le_renewalU (p := q.map lstep) x
  simp [prefixDens, Lsum, div_self (by linarith : renewalU (q.map lstep) x ≠ 0)]

theorem prefixDens_succ (x n : ℕ) (u : ℕ → α) :
    prefixDens q lstep x (n + 1) u =
      prefixDens q lstep x n u *
        (hWeight (q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat (lstep (u n)) * q {u n}) := by
  unfold prefixDens
  rw [Finset.prod_range_succ]
  by_cases H : ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j u
  · have hn := H n le_rfl
    have hy : (((x : ℤ) + Lsum lstep n u).toNat : ℤ) = (x : ℤ) + Lsum lstep n u := by omega
    have hUx := one_le_renewalU (p := q.map lstep) x
    have hUy := one_le_renewalU (p := q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat
    by_cases c : 0 ≤ (x : ℤ) + Lsum lstep (n + 1) u
    · have hc : ∀ j ≤ n + 1, 0 ≤ (x : ℤ) + Lsum lstep j u := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | h
        · exact H j (by omega)
        · subst h; exact c
      have e : (x : ℤ) + Lsum lstep (n + 1) u =
          (((x : ℤ) + Lsum lstep n u).toNat : ℤ) + lstep (u n) := by
        rw [hy, Lsum_succ]; ring
      rw [if_pos hc, if_pos H]
      simp only [hWeight, hWeightR, ← e, if_pos c]
      rw [mul_assoc, mul_assoc, mul_comm (q {u n}), ← mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul (by positivity)]
      have : renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat /
          renewalU (q.map lstep) x *
          (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep (n + 1) u).toNat /
            renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat) =
          renewalU (q.map lstep) ((x : ℤ) + Lsum lstep (n + 1) u).toNat /
            renewalU (q.map lstep) x := by
        field_simp
      rw [this]
    · have hc : ¬ ∀ j ≤ n + 1, 0 ≤ (x : ℤ) + Lsum lstep j u := fun h => c (h _ le_rfl)
      have e : (x : ℤ) + Lsum lstep (n + 1) u =
          (((x : ℤ) + Lsum lstep n u).toNat : ℤ) + lstep (u n) := by
        rw [hy, Lsum_succ]; ring
      rw [if_neg hc, if_pos H]
      have h0 : hWeight (q.map lstep) ((x : ℤ) + Lsum lstep n u).toNat (lstep (u n)) = 0 := by
        simp [hWeight, hWeightR_eq_zero_of_neg (by rw [← e]; omega :
          ((((x : ℤ) + Lsum lstep n u).toNat : ℕ) : ℤ) + lstep (u n) < 0)]
      rw [h0]; simp
  · have hc : ¬ ∀ j ≤ n + 1, 0 ≤ (x : ℤ) + Lsum lstep j u := fun h => H fun j hj => h j (by omega)
    rw [if_neg hc, if_neg H]; simp

/-- **HT1b (existence half).** The prefix density (3.4):
`P̂ₓ[ω_i = u_i, i < n] = (∏_{i<n} q{u_i}) · U(x + L_n) / U(x) · 1{x + L_j ≥ 0, j ≤ n}`. -/
theorem Phat_cyl (x : ℕ) : ∀ (n : ℕ) (u : ℕ → α), Phat q lstep x (cyl n u) = prefixDens q lstep x n u
  | 0, u => by
    have : cyl 0 u = Set.univ := by ext; simp [cyl]
    rw [this, prefixDens_zero]; exact measure_univ
  | 1, u => by
    rw [Phat_cyl_one, qHat_apply_singleton, prefixDens_succ, prefixDens_zero, one_mul]
    simp [Lsum]
  | n + 2, u => by
    rw [Phat_cyl_succ_succ, Phat_cyl x (n + 1) u, prefixDens_succ x (n + 1) u, qHat_apply_singleton]

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
