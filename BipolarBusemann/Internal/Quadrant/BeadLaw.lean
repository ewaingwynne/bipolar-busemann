/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Walk.Lemmas
public import BipolarBusemann.Internal.Quadrant.Law

/-!
# Lemma 3.14, probability identity (packet G8, steps S314.4)

For a word `u` whose first coordinate stays non-negative, the quadrant law of the cylinder of `u`
intersected with `B_{|u|} = {L̂(j) ≥ L̂(|u|) for all j ≥ |u|}` is the free-walk weight `∏ ν(u_i)`: the
two `U` factors cancel, `P̂[cyl u] = ν(u) U(L(u))/U(0)` by (3.4) and
`P̂_{L(u)}[L̂ ≥ L̂(|u|) forever] = U(0)/U(L(u))` by Lemma 3.10, with `U(0) = 1`
(`paper.txt:L1932-2025`, (3.12)-(3.14)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.Fluct BipolarBusemann.Infrastructure.Walk.CondWalk

/-- A quadrant law started at `0` is the conditioned walk law `P̂_0`. -/
theorem eq_Phat_of_quadrantLaw (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    μ = Phat W.nu Lstep 0 := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  obtain ⟨m, _, hm⟩ := existsUnique_isQuadrantLaw W 0
  exact (hm μ ⟨inferInstance, hμ⟩).trans (hm _ ⟨inferInstance, isQuadrantLaw_Phat W 0⟩).symm

theorem U_zero_eq_one (W : Weights) : W.U 0 = 1 := by
  have := U_natCast W 0
  rw [Nat.cast_zero] at this
  rw [this, renewalU_zero, ENNReal.ofReal_one]

theorem U_natCast_pos_ne_top (W : Weights) (n : ℕ) : W.U (n : ℝ≥0) ≠ 0 ∧ W.U (n : ℝ≥0) ≠ ⊤ := by
  rw [U_natCast]
  exact ⟨(ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_renewalU _))).ne',
    ENNReal.ofReal_ne_top⟩

/-- The list cylinder `{ζ | ∀ i < |u|, ζ i = u[i]}` as the generic cylinder `cyl |u| v`. -/
def listSeq (u : List Step) : ℕ → Step := fun i => u.getD i .east

theorem listCyl_eq (u : List Step) :
    {ζ : ℕ → Step | ∀ i (h : i < u.length), ζ i = u[i]} = cyl u.length (listSeq u) := by
  ext ζ
  simp only [Set.mem_ofPred_eq, cyl, listSeq]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rw [List.getD_eq_getElem _ _ hi]; exact h i hi
  · rw [h i hi, List.getD_eq_getElem _ _ hi]

theorem Lsum_listSeq (u : List Step) {j : ℕ} (hj : j ≤ u.length) :
    Lsum Lstep j (listSeq u) = (partSum u j).1 := by
  rw [partSum_fst_eq u j hj]
  rfl

theorem ZwalkN_fst_eq_Lsum (j : ℕ) (ζ : ℕ → Step) : (ZwalkN ζ j).1 = Lsum Lstep j ζ :=
  (Lsum_Lstep j ζ).symm

/-- On the cylinder of `u` (ending at height `y`), `B_n` is the shifted event `{L̂ ≥ 0 forever}`. -/
theorem listCyl_inter_quadB (u : List Step) (y : ℕ) (hy : (y : ℤ) = (partSum u u.length).1) :
    cyl u.length (listSeq u) ∩ quadB u.length =
      cyl u.length (listSeq u) ∩ shiftN u.length ⁻¹'
        {ω : ℕ → Step | ∀ j, (y : ℤ) - ((0 : ℕ) : ℤ) ≤ (y : ℤ) + (ZwalkN ω j).1} := by
  ext ζ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hζ => ?_
  have hL : (ZwalkN ζ u.length).1 = (y : ℤ) := by
    rw [hy, ZwalkN_fst_eq_Lsum, ← Lsum_listSeq u le_rfl]
    exact Lsum_congr (le_refl _) fun i hi => hζ i hi
  simp only [quadB, Set.mem_ofPred_eq]
  constructor
  · intro h j
    have := h (u.length + j) (by omega)
    have h2 : (ZwalkN ζ (u.length + j)).1 = (y : ℤ) + (ZwalkN (shiftN u.length ζ) j).1 := by
      rw [ZwalkN_fst_eq_Lsum, Lsum_add_shift, ← ZwalkN_fst_eq_Lsum, hL, ZwalkN_fst_eq_Lsum (j := j)]
    rw [hL, h2] at this
    simp only [Nat.cast_zero, sub_zero]
    omega
  · intro h j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h2 : (ZwalkN ζ (u.length + i)).1 = (y : ℤ) + (ZwalkN (shiftN u.length ζ) i).1 := by
      rw [ZwalkN_fst_eq_Lsum, Lsum_add_shift, ← ZwalkN_fst_eq_Lsum, hL, ZwalkN_fst_eq_Lsum (j := i)]
    have := h i
    rw [hL, h2]
    simp only [Nat.cast_zero, sub_zero] at this
    omega

/-- **Probability identity of Lemma 3.14** (3.12)-(3.14): for a word `u` with `L ≥ 0` along it,
`P̂[cyl u ∩ B_{|u|}] = ∏ ν(u_i)`. -/
theorem quadrantLaw_cyl_inter_quadB (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) (u : List Step) (hok : ∀ j ≤ u.length, 0 ≤ (partSum u j).1) :
    μ ({ζ : ℕ → Step | ∀ i (h : i < u.length), ζ i = u[i]} ∩ quadB u.length) =
      (u.map fun s => W.nu {s}).prod := by
  have hℓ := hok u.length le_rfl
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = (partSum u u.length).1 := ⟨_, Int.toNat_of_nonneg hℓ⟩
  have hcyl := hμ u
  rw [if_pos (by simpa using hok)] at hcyl
  rw [eq_Phat_of_quadrantLaw W hμ] at hcyl ⊢
  rw [listCyl_eq, listCyl_inter_quadB u y hy]
  rw [listCyl_eq] at hcyl
  have hmeas : MeasurableSet {ω : ℕ → Step | ∀ j, (y : ℤ) - ((0 : ℕ) : ℤ) ≤ (y : ℤ) + (ZwalkN ω j).1} := by
    have := measurableSet_forall_le Lstep ((y : ℤ) - ((0 : ℕ) : ℤ)) (y : ℤ)
    simpa only [Lsum_Lstep] using this
  rw [Phat_cyl_inter_shift 0 u.length (listSeq u) hmeas]
  have hsum : (((0 : ℕ) : ℤ) + Lsum Lstep u.length (listSeq u)).toNat = y := by
    rw [Lsum_listSeq u le_rfl]; omega
  rw [hsum, Phat_forever_ge_frozen W (Nat.zero_le y)]
  simp only [Nat.cast_zero, Nat.cast_zero] at hcyl ⊢
  have hy2 : (((0 : ℤ) + (partSum u u.length).1).toNat) = y := by omega
  rw [hy2, U_zero_eq_one] at hcyl
  rw [hcyl, U_zero_eq_one]
  obtain ⟨h0, h1⟩ := U_natCast_pos_ne_top W y
  rw [div_one, one_div, mul_assoc, ENNReal.mul_inv_cancel h0 h1, mul_one]

/-- `quadrantLaw_cyl_inter_quadB` with the length written as a free `n`. -/
theorem quadrantLaw_cyl_inter_quadB' (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) (u : List Step) (hok : ∀ j ≤ u.length, 0 ≤ (partSum u j).1) {n : ℕ}
    (hn : u.length = n) :
    μ ({ζ : ℕ → Step | ∀ i (h : i < u.length), ζ i = u[i]} ∩ quadB n) =
      (u.map fun s => W.nu {s}).prod := by
  subst hn
  exact quadrantLaw_cyl_inter_quadB W hμ u hok

end BipolarBusemann.Internal.Quadrant

end
