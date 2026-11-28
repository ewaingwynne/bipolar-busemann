module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal
public import BipolarBusemann.Infrastructure.Walk.Fluct.LadderLaw

/-!
# The B-comb identity (packet B4, BL1)

For an upward skip-free nonnegative path `l` (`l 0 = 0`, `l (j+1) ≤ l j + 1`) of length `n`, the admissible
up-steps are in bijection with the levels `f ∈ [1, l n]`: the level `f` is reached last, and for the first
time for good, at the up-step `t(f) = 1 + max {t : l t < f}`.  Together with the renewal equation for the
renewal function `U` (whose ladder law is the exact `h(j) = P[a ≤ -j] / ν₁` of `ladderLaw_eq`) this gives
the B-comb identity in first-step form (`bcomb_identity`):

`ν₁ · U(l n) = ν₁ + ∑_{a admissible} P[a ≤ -(l a + 1)] · U(l n - l a - 1)`,

which is the identity `∑_S ∏ h(f_i - f_{i-1}) = U(l n)` (sum over admissible sets `S`) peeled at its first
element.  The first-step form is what the strong-Markov recursion of `ZhatLaw*` consumes.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open scoped ENNReal
open MeasureTheory

open Classical in
/-- The admissible up-steps of the path `l|[0,n]`: `l (a+1) = l a + 1` and `l ≥ l a + 1` on `[a+1, n]`. -/
noncomputable def combIdx (l : ℕ → ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun a => l (a + 1) = l a + 1 ∧ ∀ j ∈ Finset.Icc (a + 1) n, l a + 1 ≤ l j

theorem mem_combIdx {l : ℕ → ℤ} {n a : ℕ} :
    a ∈ combIdx l n ↔ a < n ∧ l (a + 1) = l a + 1 ∧ ∀ j, a + 1 ≤ j → j ≤ n → l a + 1 ≤ l j := by
  simp only [combIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj hj' => h3 j ⟨hj, hj'⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj => h3 j hj.1 hj.2⟩

/-- **Level bijection.**  The admissible up-steps correspond to the levels `1, …, l n`, via `a ↦ l a + 1`. -/
theorem sum_combIdx {M : Type*} [AddCommMonoid M] (l : ℕ → ℤ) (n : ℕ) (h0 : l 0 = 0)
    (hnn : ∀ j ≤ n, 0 ≤ l j) (hstep : ∀ j < n, l (j + 1) ≤ l j + 1) (Φ : ℕ → M) :
    ∑ a ∈ combIdx l n, Φ (l a + 1).toNat = ∑ f ∈ Finset.Icc 1 (l n).toNat, Φ f := by
  refine Finset.sum_bij (fun a _ => (l a + 1).toNat) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := mem_combIdx.1 ha
    have := h3 n (by omega) le_rfl
    have := hnn a (by omega)
    simp only [Finset.mem_Icc]; omega
  · intro a ha a' ha' he
    obtain ⟨h1, h2, h3⟩ := mem_combIdx.1 ha
    obtain ⟨h1', h2', h3'⟩ := mem_combIdx.1 ha'
    have e1 := hnn a (by omega)
    have e2 := hnn a' (by omega)
    have he' : l a = l a' := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := h3 a' (by omega) (by omega); omega
    · have := h3' a (by omega) (by omega); omega
  · intro f hf
    simp only [Finset.mem_Icc] at hf
    classical
    set a := Nat.findGreatest (fun t => l t < (f : ℤ)) n with ha
    have hex : l 0 < (f : ℤ) := by omega
    have hspec : l a < f := Nat.findGreatest_spec (P := fun t => l t < (f : ℤ)) (Nat.zero_le n) hex
    have han : a ≤ n := Nat.findGreatest_le n
    have hgt : ∀ j, a < j → j ≤ n → (f : ℤ) ≤ l j := fun j hj hj' => by
      have := Nat.findGreatest_is_greatest (P := fun t => l t < (f : ℤ)) hj hj'
      omega
    have han' : a < n := by
      rcases Nat.lt_or_ge a n with h | h
      · exact h
      · have : a = n := by omega
        rw [this] at hspec; omega
    have hs := hstep a han'
    have hf1 := hgt (a + 1) (by omega) (by omega)
    refine ⟨a, mem_combIdx.2 ⟨han', by omega, fun j hj hj' => ?_⟩, by omega⟩
    have := hgt j (by omega) hj'
    omega
  · intro a ha; rfl

/-- The renewal equation `ν₁ U(m) = ν₁ + ∑_{f=1}^m P[a ≤ -f] U(m - f)` in `ℝ≥0∞` (`h(f) = P[a ≤ -f] / ν₁` is the
exact ladder law, `ladderLaw_eq`). -/
theorem renewal_ennreal {p : Measure ℤ} [SkipFreeStepLaw p] (m : ℕ) :
    p {1} * ENNReal.ofReal (renewalU p m) =
      p {1} + ∑ f ∈ Finset.Icc 1 m, p (Set.Iic (-(f : ℤ))) * ENNReal.ofReal (renewalU p (m - f)) := by
  have hu : 0 < upProb p := SkipFreeStepLaw.upProb_pos
  have e := renewalU_eq_one_add_sum_tail (p := p) m
  have key : upProb p * renewalU p m = upProb p +
      ∑ j ∈ Finset.Icc 1 m, p.real (Set.Iic (-(j : ℤ))) * renewalU p (m - j) := by
    have : upProb p * renewalU p m = upProb p * (1 + ∑ j ∈ Finset.Icc 1 m,
        p.real (Set.Iic (-(j : ℤ))) / upProb p * renewalU p (m - j)) := by rw [← e]
    rw [this, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h1 := congrArg ENNReal.ofReal key
  have hU : ∀ x, 0 ≤ renewalU p x := fun x => zero_le_one.trans (one_le_renewalU x)
  rw [ENNReal.ofReal_mul hu.le, ENNReal.ofReal_add hu.le
    (Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (hU _)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg measureReal_nonneg (hU _))] at h1
  have hp1 : ENNReal.ofReal (upProb p) = p {1} := by
    unfold upProb; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hp1] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul measureReal_nonneg]
  congr 1
  simp only [Measure.real]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **BL1, the B-comb identity** (first-step form).  For a nonnegative upward skip-free path `l`, `l 0 = 0`:
`ν₁ U(l n) = ν₁ + ∑_{a admissible} P[a ≤ -(l a + 1)] · U(l n - l a - 1)`. -/
theorem bcomb_identity {p : Measure ℤ} [SkipFreeStepLaw p] (l : ℕ → ℤ) (n : ℕ) (h0 : l 0 = 0)
    (hnn : ∀ j ≤ n, 0 ≤ l j) (hstep : ∀ j < n, l (j + 1) ≤ l j + 1) :
    p {1} * ENNReal.ofReal (renewalU p (l n).toNat) =
      p {1} + ∑ a ∈ combIdx l n, p (Set.Iic (-(l a + 1))) *
        ENNReal.ofReal (renewalU p (l n - (l a + 1)).toNat) := by
  rw [renewal_ennreal (p := p) (l n).toNat]
  congr 1
  rw [← sum_combIdx (M := ℝ≥0∞) l n h0 hnn hstep
    (fun f => p (Set.Iic (-(f : ℤ))) * ENNReal.ofReal (renewalU p ((l n).toNat - f)))]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := mem_combIdx.1 ha
  have := hnn a (by omega)
  have := h3 n (by omega) le_rfl
  have e1 : (((l a + 1).toNat : ℕ) : ℤ) = l a + 1 := by omega
  have e2 : (l n - (l a + 1)).toNat = (l n).toNat - (l a + 1).toNat := by omega
  rw [e1, e2]

end BipolarBusemann.Internal.Section4

end
