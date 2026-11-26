/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma310

/-!
# Markov property at deterministic times and regeneration (HT3, part 2; design H4)

* `Phat_cyl_inter_shift`: `P̂ₓ(cyl n u ∩ θₙ⁻¹ B) = P̂ₓ(cyl n u) · P̂_{x + L_n(u)}(B)`;
* `Phat_cyl_forever`: `P̂ₓ[prefix = u, L_j ≥ 0 for all j] = (∏ q{u_i}) · U(L_n(u))/U(x) · 1{L_j(u) ≥ 0, j ≤ n}`
  (Lemma 3.10 with `s = L_n(u)`);
* `Phat_inter_forever`: conditionally on `{L̂ ≥ x forever}` the walk has the law `P̂₀`:
  `P̂ₓ(A ∩ {L ≥ 0 forever}) = P̂ₓ{L ≥ 0 forever} · P̂₀(A)` (and `P̂ₓ{L ≥ 0 forever} = 1/U(x)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ}

/-- Concatenation of the prefix `u` (length `n`) with the sequence `v`. -/
def catSeq (n : ℕ) (u v : ℕ → α) : ℕ → α := fun i => if i < n then u i else v (i - n)

theorem cyl_inter_shift (n m : ℕ) (u v : ℕ → α) :
    cyl n u ∩ shiftN n ⁻¹' cyl m v = cyl (n + m) (catSeq n u v) := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, cyl, Set.mem_ofPred_eq, shiftN, catSeq]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i < n
    · simp [h, h1 i h]
    · have := h2 (i - n) (by omega)
      simpa [h, show n + (i - n) = i by omega] using this
  · intro h
    refine ⟨fun i hi => by simpa [hi] using h i (by omega), fun i hi => ?_⟩
    simpa using h (n + i) (by omega)

theorem Lsum_catSeq (n m : ℕ) (u v : ℕ → α) :
    Lsum lstep (n + m) (catSeq n u v) = Lsum lstep n u + Lsum lstep m v := by
  unfold Lsum
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [catSeq, Finset.mem_range.1 hi]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [catSeq]

theorem Lsum_add_shift (n j : ℕ) (ω : ℕ → α) :
    Lsum lstep (n + j) ω = Lsum lstep n ω + Lsum lstep j (shiftN n ω) := by
  unfold Lsum shiftN
  rw [Finset.sum_range_add]

theorem prefixDens_congr (x n : ℕ) {u u' : ℕ → α} (h : ∀ i < n, u i = u' i) :
    prefixDens q lstep x n u = prefixDens q lstep x n u' := by
  unfold prefixDens
  have h1 : ∀ j ≤ n, Lsum lstep j u = Lsum lstep j u' := fun j hj => Lsum_congr hj h
  rw [h1 n le_rfl]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  · congr 1
    apply propext
    exact forall_congr' fun j => imp_congr_right fun hj => by rw [h1 j hj]

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem prefixDens_ne_zero_imp {x n : ℕ} {u : ℕ → α} (h : prefixDens q lstep x n u ≠ 0) :
    ∀ j ≤ n, 0 ≤ (x : ℤ) + Lsum lstep j u := by
  by_contra hc
  exact h (by simp [prefixDens, hc])

theorem prefixDens_catSeq (x n m : ℕ) (u v : ℕ → α) :
    prefixDens q lstep x (n + m) (catSeq n u v) =
      prefixDens q lstep x n u *
        prefixDens q lstep ((x : ℤ) + Lsum lstep n u).toNat m v := by
  induction m with
  | zero =>
    rw [prefixDens_zero, mul_one]
    exact prefixDens_congr x n fun i hi => by simp [catSeq, hi]
  | succ m ih =>
    rw [← add_assoc, prefixDens_succ, ih, prefixDens_succ (n := m)]
    by_cases hA : prefixDens q lstep x n u = 0
    · simp [hA]
    · have hok := prefixDens_ne_zero_imp hA
      have hn := hok n le_rfl
      have e1 : catSeq n u v (n + m) = v m := by simp [catSeq]
      have e2 : ((x : ℤ) + Lsum lstep (n + m) (catSeq n u v)).toNat =
          ((((x : ℤ) + Lsum lstep n u).toNat : ℕ) + Lsum lstep m v : ℤ).toNat := by
        rw [Lsum_catSeq]; congr 1; omega
      rw [e1, e2]; ring

/-- Markov property of `P̂` at a deterministic time `n`. -/
theorem Phat_cyl_inter_shift (x n : ℕ) (u : ℕ → α) {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    Phat q lstep x (cyl n u ∩ shiftN n ⁻¹' B) =
      Phat q lstep x (cyl n u) * Phat q lstep ((x : ℤ) + Lsum lstep n u).toNat B := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  set y := ((x : ℤ) + Lsum lstep n u).toNat with hy
  have key : ((Phat q lstep x).restrict (cyl n u)).map (shiftN n) =
      Phat q lstep x (cyl n u) • Phat q lstep y := by
    refine ext_of_cyl_finite (fun m v => ?_) ?_
    · rw [Measure.map_apply (measurable_shiftN n) (measurableSet_cyl m v),
        Measure.restrict_apply ((measurable_shiftN n) (measurableSet_cyl m v)),
        Measure.smul_apply, smul_eq_mul, Set.inter_comm, cyl_inter_shift, Phat_cyl, Phat_cyl,
        Phat_cyl, prefixDens_catSeq]
    · rw [Measure.map_apply (measurable_shiftN n) MeasurableSet.univ]
      simp
  have := congrArg (fun m => m B) key
  rw [Measure.map_apply (measurable_shiftN n) hB,
    Measure.restrict_apply ((measurable_shiftN n) hB), Measure.smul_apply, smul_eq_mul,
    Set.inter_comm] at this
  exact this

theorem measurableSet_forall_le (lstep : α → ℤ) (c d : ℤ) :
    MeasurableSet {ω : ℕ → α | ∀ j, c ≤ d + Lsum lstep j ω} := by
  have : {ω : ℕ → α | ∀ j, c ≤ d + Lsum lstep j ω} = ⋂ j, {ω | c ≤ d + Lsum lstep j ω} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (measurable_const.add (measurable_Lsum lstep j))

/-- The event `{L̂ ≥ x forever}`, written for the increments: `L_j ≥ 0` for all `j`. -/
def Fnn (lstep : α → ℤ) : Set (ℕ → α) := {ω | ∀ j, 0 ≤ Lsum lstep j ω}

theorem Fnn_eq (lstep : α → ℤ) : Fnn lstep = {ω | ∀ j, (0 : ℤ) ≤ 0 + Lsum lstep j ω} := by
  ext ω; simp [Fnn]

theorem measurableSet_Fnn (lstep : α → ℤ) : MeasurableSet (Fnn lstep) := by
  rw [Fnn_eq]; exact measurableSet_forall_le lstep 0 0

/-- **H4 (probability of never going below the start).** `P̂ₓ[L_j ≥ 0 for all j] = 1/U(x)`
(Lemma 3.10 with `s = 0`). -/
theorem Phat_Fnn (x : ℕ) :
    Phat q lstep x (Fnn lstep) = ENNReal.ofReal (1 / renewalU (q.map lstep) x) := by
  have := Phat_forever_ge (q := q) (lstep := lstep) (x := x) (s := 0) (Nat.zero_le _)
  rw [renewalU_zero] at this
  rw [← this]
  congr 1
  ext ω; simp [Fnn]

/-- **H4 (cylinder form, Lemma 3.10 with `s = L_n(u)`).**
`P̂ₓ[prefix = u, L_j ≥ 0 for all j] = (∏ q{u_i}) · U(L_n(u))/U(x) · 1{L_j(u) ≥ 0, j ≤ n}`. -/
theorem Phat_cyl_inter_Fnn (x n : ℕ) (u : ℕ → α) :
    Phat q lstep x (cyl n u ∩ Fnn lstep) =
      (∏ i ∈ range n, q {u i}) *
        if ∀ j ≤ n, 0 ≤ Lsum lstep j u then
          ENNReal.ofReal (renewalU (q.map lstep) (Lsum lstep n u).toNat /
            renewalU (q.map lstep) x)
        else 0 := by
  by_cases hok : ∀ j ≤ n, 0 ≤ Lsum lstep j u
  · rw [if_pos hok]
    set l := Lsum lstep n u with hl
    have hl0 : 0 ≤ l := hok n le_rfl
    set y := ((x : ℤ) + l).toNat with hy
    have hyl : (y : ℤ) = x + l := by omega
    have hset : cyl n u ∩ Fnn lstep = cyl n u ∩ shiftN n ⁻¹'
        {ω | ∀ j, (y : ℤ) - (l.toNat : ℕ) ≤ (y : ℤ) + Lsum lstep j ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Fnn, and_congr_right_iff]
      intro hω
      have hLn : Lsum lstep n ω = l := Lsum_congr le_rfl (fun i hi => hω i hi)
      constructor
      · intro h j
        have := h (n + j)
        rw [Lsum_add_shift, hLn] at this
        omega
      · intro h j
        rcases le_total j n with hj | hj
        · rw [Lsum_congr hj (fun i hi => hω i hi)]; exact hok j hj
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
          have := h k
          rw [Lsum_add_shift, hLn]
          omega
    rw [hset, Phat_cyl_inter_shift x n u (by
      have := measurableSet_forall_le lstep ((y : ℤ) - (l.toNat : ℕ)) (y : ℤ)
      exact this), Phat_cyl, Phat_forever_ge (by omega : l.toNat ≤ y)]
    unfold prefixDens
    rw [if_pos (fun j hj => by have := hok j hj; omega), mul_assoc, ← ENNReal.ofReal_mul]
    · congr 2
      have hUx : 0 < renewalU (q.map lstep) x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
      have hUy : 0 < renewalU (q.map lstep) y := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
      have : ((x : ℤ) + l).toNat = y := rfl
      rw [this]
      field_simp
    · exact div_nonneg (le_trans zero_le_one (one_le_renewalU _)) (le_trans zero_le_one (one_le_renewalU _))
  · rw [if_neg hok, mul_zero]
    have : cyl n u ∩ Fnn lstep = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hω hF
      apply hok
      intro j hj
      rw [← Lsum_congr hj (fun i hi => hω i hi)]
      exact hF j
    rw [this, measure_empty]

/-- **H4 (regeneration, general `U`).** Conditionally on `{L̂ ≥ x forever}`, the walk started at
`x` has the law `P̂₀`: `P̂ₓ(A ∩ {L ≥ 0 forever}) = P̂ₓ{L ≥ 0 forever} · P̂₀(A)`. -/
theorem Phat_inter_Fnn (x : ℕ) {A : Set (ℕ → α)} (hA : MeasurableSet A) :
    Phat q lstep x (A ∩ Fnn lstep) = Phat q lstep x (Fnn lstep) * Phat q lstep 0 A := by
  haveI : Nonempty α := nonempty_of_isProbabilityMeasure q
  have key : (Phat q lstep x).restrict (Fnn lstep) = Phat q lstep x (Fnn lstep) • Phat q lstep 0 := by
    refine ext_of_cyl_finite (fun n u => ?_) (by simp)
    rw [Measure.restrict_apply (measurableSet_cyl n u), Measure.smul_apply, smul_eq_mul,
      Phat_cyl_inter_Fnn, Phat_Fnn, Phat_cyl]
    unfold prefixDens
    by_cases hok : ∀ j ≤ n, 0 ≤ Lsum lstep j u
    · rw [if_pos hok, if_pos (fun j hj => by simpa using hok j hj)]
      simp only [Nat.cast_zero, zero_add, renewalU_zero, div_one, ENNReal.ofReal_div_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_renewalU (p := q.map lstep) x))]
      have hU : 0 < renewalU (q.map lstep) x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.ofReal_one, one_mul]
      ring
    · rw [if_neg hok, if_neg (fun h => hok fun j hj => by simpa using h j hj)]; simp
  have := congrArg (fun m => m A) key
  rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul] at this
  exact this

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
