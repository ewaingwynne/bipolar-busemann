/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal

/-!
# Harmonicity of the renewal function (FL8, design F5 (f))

For every `x ≥ 0`, `∑_{a ≥ -x} p{a} U(x + a) = U(x)` (`sum_stepLaw_mul_renewalU`,
`tsum_stepLaw_mul_renewalU`).  The proof is algebraic: the renewal equation (b) for `x` and `x + 1`,
the explicit law `h(j) = p{a ≤ -j}/p{1}` of `H_1`, and the mass identities
`p{a ≤ -j} = p{a ≤ -(j+1)} + p{-j}`, `p{a ≤ 0} + p{1} = 1`.
This is the input for the conditioned (`h`-transformed) walk `P̂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.Fluct

open BipolarBusemann.Infrastructure.Walk

variable {p : Measure ℤ}

/-! ### F5(f): harmonicity -/

theorem stepTail_real_succ_add (j : ℕ) [IsProbabilityMeasure p] :
    p.real (Set.Iic (-(j : ℤ))) = p.real (Set.Iic (-((j + 1 : ℕ) : ℤ))) + p.real {-(j : ℤ)} := by
  have : Set.Iic (-(j : ℤ)) = Set.Iic (-((j + 1 : ℕ) : ℤ)) ∪ {-(j : ℤ)} := by
    ext a; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; push_cast; omega
  rw [this, measureReal_union _ (measurableSet_singleton _)]
  rw [Set.disjoint_singleton_right]; simp

theorem stepTail_real_zero_add [SkipFreeStepLaw p] : p.real (Set.Iic 0) + upProb p = 1 := by
  have hm : MeasurableSet (Set.Iic (0 : ℤ) ∪ {1}) := measurableSet_Iic.union (measurableSet_singleton _)
  have h1 : p (Set.Iic (0 : ℤ) ∪ {1}) = 1 := by
    refine (prob_compl_eq_zero_iff hm).1 ?_
    have := SkipFreeStepLaw.ae_le_one (p := p)
    rw [ae_iff] at this
    refine measure_mono_null (fun a ha => ?_) this
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff, not_or] at ha
    simp only [Set.mem_ofPred_eq, not_le]; omega
  have h2 := measureReal_union (μ := p) (Set.disjoint_left.2 (fun a (ha : a ∈ Set.Iic (0 : ℤ)) hb => by
      simp only [Set.mem_Iic, Set.mem_singleton_iff] at ha hb; omega)) (measurableSet_singleton (1 : ℤ))
  have h3 : p.real (Set.Iic (0 : ℤ) ∪ {1}) = 1 := by rw [Measure.real, h1]; simp
  rw [h3] at h2
  rw [h2]; unfold upProb; simp [Measure.real]

theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (x : ℕ) :
    ∑ j ∈ Finset.Icc 1 x, f j = ∑ i ∈ Finset.range x, f (i + 1) := by
  induction x with
  | zero => simp
  | succ x ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]


section Harmonic

variable [h : SkipFreeStepLaw p]

/-- `ν₁ (U(x+1) - U(x)) = p{a ≤ -1} U(x) - ∑_{j=1}^x p{-j} U(x-j)`. -/
theorem upProb_mul_renewalU_succ_sub (x : ℕ) :
    upProb p * (renewalU p (x + 1) - renewalU p x) =
      p.real (Set.Iic (-((1 : ℕ) : ℤ))) * renewalU p x -
        ∑ i ∈ Finset.range x, p.real {-((i + 1 : ℕ) : ℤ)} * renewalU p (x - (i + 1)) := by
  have hν : upProb p ≠ 0 := SkipFreeStepLaw.upProb_pos.ne'
  have e1 := renewalU_eq_one_add_sum_tail (p := p) x
  have e2 := renewalU_eq_one_add_sum_tail (p := p) (x + 1)
  rw [sum_Icc_one_eq_sum_range] at e1 e2
  rw [Finset.sum_range_succ'] at e2
  have key : renewalU p (x + 1) - renewalU p x =
      p.real (Set.Iic (-((1 : ℕ) : ℤ))) / upProb p * renewalU p x -
        ∑ i ∈ Finset.range x, p.real {-((i + 1 : ℕ) : ℤ)} / upProb p * renewalU p (x - (i + 1)) := by
    simp only [Nat.zero_add, Nat.add_sub_cancel] at e2
    have hsum : ∑ i ∈ Finset.range x, p.real (Set.Iic (-((i + 1 + 1 : ℕ) : ℤ))) / upProb p *
          renewalU p (x + 1 - (i + 1 + 1)) -
        ∑ i ∈ Finset.range x, p.real (Set.Iic (-((i + 1 : ℕ) : ℤ))) / upProb p *
          renewalU p (x - (i + 1)) =
        -∑ i ∈ Finset.range x, p.real {-((i + 1 : ℕ) : ℤ)} / upProb p * renewalU p (x - (i + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show x + 1 - (i + 1 + 1) = x - (i + 1) by omega, stepTail_real_succ_add (i + 1)]
      ring
    linarith [e1, e2, hsum]
  rw [key, mul_sub, Finset.mul_sum]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp



/-- **F5(f)** (harmonicity of `U`): for every `x ≥ 0`, `∑_{a ≥ -x} p{a} U(x + a) = U(x)`.
Only `a ≤ 1` contributes, since `p{a > 1} = 0`. -/
theorem sum_stepLaw_mul_renewalU (x : ℕ) :
    ∑ a ∈ Finset.Icc (-(x : ℤ)) 1, p.real {a} * renewalU p (x + a).toNat = renewalU p x := by
  have hre : ∑ a ∈ Finset.Icc (-(x : ℤ)) 1, p.real {a} * renewalU p (x + a).toNat =
      ∑ i ∈ Finset.range (x + 2), p.real {1 - (i : ℤ)} * renewalU p (x + 1 - i) := by
    refine Finset.sum_nbij' (fun a => (1 - a).toNat) (fun i => 1 - (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have e1 : ((1 - a).toNat : ℤ) = 1 - a := by omega
      have e2 : 1 - ((1 - a).toNat : ℤ) = a := by omega
      have e3 : (x + a).toNat = x + 1 - (1 - a).toNat := by omega
      rw [e2, e3]
  rw [hre, Finset.sum_range_succ', Finset.sum_range_succ']
  have hν := upProb_mul_renewalU_succ_sub (p := p) x
  have h0 := stepTail_real_zero_add (p := p)
  have h1 := stepTail_real_succ_add (p := p) 0
  have hsum : ∑ i ∈ Finset.range x, p.real {1 - ((i + 1 + 1 : ℕ) : ℤ)} * renewalU p (x + 1 - (i + 1 + 1)) =
      ∑ i ∈ Finset.range x, p.real {-((i + 1 : ℕ) : ℤ)} * renewalU p (x - (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show x + 1 - (i + 1 + 1) = x - (i + 1) by omega]
    congr 3
  rw [hsum]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.sub_zero, show (1 : ℤ) - (0 + 1 : ℕ) = 0 by simp,
    Nat.add_sub_cancel, Nat.zero_add] at *
  have hp1 : p.real {1} = upProb p := by unfold upProb; simp [Measure.real]
  simp only [neg_zero, Nat.cast_zero, sub_self] at h1 ⊢
  rw [hp1]
  have key : p.real {0} + upProb p + p.real (Set.Iic (-1)) = 1 := by linarith
  linear_combination hν + renewalU p x * key

theorem stepLaw_real_eq_zero_of_one_lt {a : ℤ} (ha : 1 < a) : p.real {a} = 0 := by
  have := SkipFreeStepLaw.ae_le_one (p := p)
  rw [ae_iff] at this
  simp only [Measure.real]
  rw [measure_mono_null (t := {a | ¬ a ≤ 1}) (fun b hb => by
    simp only [Set.mem_singleton_iff] at hb; simp only [Set.mem_ofPred_eq]; omega) this]
  simp

/-- **F5(f)** as an unrestricted sum over `a ≥ -x`. -/
theorem tsum_stepLaw_mul_renewalU (x : ℕ) :
    ∑' a : ℤ, (if -(x : ℤ) ≤ a then p.real {a} * renewalU p (x + a).toNat else 0) =
      renewalU p x := by
  rw [← sum_stepLaw_mul_renewalU x]
  rw [tsum_eq_sum (s := Finset.Icc (-(x : ℤ)) 1)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_pos (Finset.mem_Icc.1 ha).1]
  · intro a ha
    simp only [Finset.mem_Icc, not_and, not_le] at ha
    by_cases h1 : -(x : ℤ) ≤ a
    · rw [if_pos h1, stepLaw_real_eq_zero_of_one_lt (by have := ha h1; omega), zero_mul]
    · rw [if_neg h1]

end Harmonic


end BipolarBusemann.Infrastructure.Walk.Fluct
