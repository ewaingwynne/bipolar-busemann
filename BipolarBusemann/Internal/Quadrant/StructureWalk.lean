module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Assembly

/-!
# Quadrant map: almost-sure behaviour of the walk `(L̂, R̂)` (packet G0, walk part)

Consequences of `ae_infinite_AB` (infinitely many `n ≥ 1` with `A_n ∩ B_n`, Proposition 3.3's
renewal input) and `L̂ ≥ 0`:

* `L̂(n) → ∞`;
* `inf R̂ = -∞`, every `τ_k^R` is finite, and there are infinitely many weak running minima of `R̂`.

At a time `n ≥ 1` of `A_n ∩ B_n` the step is `(1, -1)`; consecutive such times make `L̂` increase by at
least one (the middle times are `≥ L̂(n)` by `B_n`), and `R̂` decreases by at least one.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem ZwalkN_zero' (ζ : ℕ → Step) : ZwalkN ζ 0 = (0, 0) := by simp [ZwalkN, Prod.ext_iff]

/-- A time `n ≥ 1` of `A_n` is a `(1,-1)` step. -/
theorem step_east_of_quadA {ζ : ℕ → Step} {n : ℕ} (hn : 1 ≤ n) (hA : ζ ∈ quadA n) :
    ζ (n - 1) = Step.east := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hA m (Nat.lt_succ_self m)
  have hs := congrArg Prod.snd (ZwalkN_succ ζ m)
  simp only [Nat.add_sub_cancel]
  cases hz : ζ m with
  | east => rfl
  | face x y =>
    rw [hz] at hs
    simp only [Step.vec, Prod.snd_add] at hs
    omega

/-- Along times of `A_n ∩ B_n`, `L̂` is unbounded: for every `K` there is such a time `n` with
`L̂(n) ≥ K`. -/
theorem exists_cutTime_L_ge {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) (K : ℕ) :
    ∃ n, 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n ∧ (K : ℤ) ≤ (ZwalkN ζ n).1 := by
  induction K with
  | zero =>
    obtain ⟨n, hn⟩ := hinf.nonempty
    exact ⟨n, hn.1, hn.2.1, hn.2.2, by simpa using hL n⟩
  | succ K ih =>
    obtain ⟨n, hn1, hnA, hnB, hK⟩ := ih
    obtain ⟨n', hn', hlt⟩ := hinf.exists_gt n
    refine ⟨n', hn'.1, hn'.2.1, hn'.2.2, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hz := step_east_of_quadA hn'.1 hn'.2.1
    simp only [Nat.add_sub_cancel] at hz
    have h1 := congrArg Prod.fst (ZwalkN_succ ζ m)
    rw [hz] at h1
    simp only [Step.vec, Prod.fst_add] at h1
    have h2 := hnB m (by omega)
    push_cast
    omega

/-- Almost surely `L̂(n) → ∞`. -/
theorem tendsto_L_of_cutTimes {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) :
    Filter.Tendsto (fun j => (ZwalkN ζ j).1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨n, -, -, hB, hK⟩ := exists_cutTime_L_ge hL hinf b.toNat
  refine ⟨n, fun j hj => ?_⟩
  have := hB j hj
  have : b ≤ ((b.toNat : ℕ) : ℤ) := Int.self_le_toNat b
  omega

/-- Along times of `A_n`, `R̂` is unbounded below: for every `K` there is a time `n ≥ 1` with `A_n` and
`R̂(n) ≤ -K`. -/
theorem exists_cutTime_R_le {ζ : ℕ → Step}
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) (K : ℕ) :
    ∃ n, 1 ≤ n ∧ ζ ∈ quadA n ∧ (ZwalkN ζ n).2 ≤ -(K : ℤ) := by
  induction K with
  | zero =>
    obtain ⟨n, hn⟩ := hinf.nonempty
    refine ⟨n, hn.1, hn.2.1, ?_⟩
    have h1 : 1 ≤ n := hn.1
    have := hn.2.1 0 (by omega)
    rw [ZwalkN_zero'] at this
    simp only at this
    simp only [Nat.cast_zero, neg_zero]
    omega
  | succ K ih =>
    obtain ⟨n, hn1, hnA, hK⟩ := ih
    obtain ⟨n', hn', hlt⟩ := hinf.exists_gt n
    refine ⟨n', hn'.1, hn'.2.1, ?_⟩
    have := hn'.2.1 n hlt
    push_cast
    omega

/-- Almost surely `inf R̂ = -∞`. -/
theorem R_unbounded_of_cutTimes {ζ : ℕ → Step}
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) :
    ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c := by
  intro c
  obtain ⟨n, -, -, hK⟩ := exists_cutTime_R_le hinf (-c).toNat
  refine ⟨n, ?_⟩
  have : -c ≤ (((-c).toNat : ℕ) : ℤ) := Int.self_le_toNat _
  omega

/-- `R̂` is skip-free downwards: `R̂(n+1) ≥ R̂(n) - 1`. -/
theorem R_succ_ge (ζ : ℕ → Step) (n : ℕ) : (ZwalkN ζ n).2 - 1 ≤ (ZwalkN ζ (n + 1)).2 := by
  have hs := congrArg Prod.snd (ZwalkN_succ ζ n)
  cases hz : ζ n with
  | east => rw [hz] at hs; simp only [Step.vec, Prod.snd_add] at hs; omega
  | face x y => rw [hz] at hs; simp only [Step.vec, Prod.snd_add] at hs; omega

/-- Every level `-k` is hit by `R̂`: `τ_k^R < ∞`. -/
theorem R_hits_of_unbounded {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (k : ℕ) :
    ∃ n, (ZwalkN ζ n).2 = -(k : ℤ) := by
  classical
  have hex : ∃ n, (ZwalkN ζ n).2 ≤ -(k : ℤ) := hR _
  refine ⟨Nat.find hex, ?_⟩
  have hspec := Nat.find_spec hex
  rcases h : Nat.find hex with _ | m
  · have h0 : (ZwalkN ζ 0).2 = 0 := by rw [ZwalkN_zero']
    rw [h] at hspec
    omega
  · have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
    have := R_succ_ge ζ m
    rw [h] at hspec
    omega

/-- Almost surely under a quadrant law, `L̂ → ∞`. -/
theorem ae_tendsto_L (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, Filter.Tendsto (fun j => (ZwalkN ζ j).1) Filter.atTop Filter.atTop := by
  filter_upwards [ae_infinite_AB W hμ, ae_L_nonneg W hμ] with ζ hinf hL
  exact tendsto_L_of_cutTimes hL hinf

/-- Almost surely under a quadrant law, `inf R̂ = -∞`. -/
theorem ae_R_unbounded (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c := by
  filter_upwards [ae_infinite_AB W hμ] with ζ hinf
  exact R_unbounded_of_cutTimes hinf

/-- Almost surely every `τ_k^R` (the first time `R̂ = -k`, `k ≥ 1`) is finite. -/
theorem ae_tauR_finite (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ k : ℕ, 1 ≤ k → ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ) := by
  filter_upwards [ae_R_unbounded W hμ] with ζ hR k hk
  obtain ⟨n, hn⟩ := R_hits_of_unbounded hR k
  refine ⟨n, ?_, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have h0 : (ZwalkN ζ 0).2 = 0 := by rw [ZwalkN_zero']
    omega
  · exact h

/-- Almost surely there are infinitely many weak running minima of `R̂`
(`R̂(j) ≤ R̂(n)` for all `n < j`). -/
theorem ae_infinite_weakMin (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {j : ℕ | ∀ n < j, (ZwalkN ζ j).2 ≤ (ZwalkN ζ n).2}.Infinite := by
  filter_upwards [ae_infinite_AB W hμ] with ζ hinf
  refine (hinf.mono ?_)
  intro n hn m hm
  have := hn.2.1 m hm
  omega

end BipolarBusemann.Internal.Quadrant

end
