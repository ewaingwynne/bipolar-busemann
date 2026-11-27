/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Walk.QuadrantLaw
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma310
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.Main
public import BipolarBusemann.Frozen.Quadrant.quadA
public import BipolarBusemann.Frozen.Quadrant.quadB

/-!
# Lemmas 3.10 and 3.12 for the frozen walk

* `Lsum_Lstep` / `Lsum_Rstep`: the generic partial sums `Lsum Lstep j ζ`, `Lsum Rstep j ζ` are the
  frozen coordinates of `ZwalkN ζ j`;
* `Phat_forever_ge_frozen` (Lemma 3.10): for `s ≤ x`,
  `P̂_x[x + L(j) ≥ x - s for all j] = U(s)/U(x)` with the frozen `W.U`;
* `Phat_quadA_eq`, `Phat_quadB_eq`: the generic events `Aset Rstep n`, `Bset Lstep n` are the frozen
  `quadA n`, `quadB n`;
* `tsum_Phat_quadA_inter_quadB` (Lemma 3.12): `∑ₙ P̂_{(0,0)}[A_n ∩ B_n] = ∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

theorem Lsum_Lstep (j : ℕ) (ζ : ℕ → Step) : Lsum Lstep j ζ = (ZwalkN ζ j).1 := by
  simp [Lsum, ZwalkN, Lstep, Prod.fst_sum]

theorem Lsum_Rstep (j : ℕ) (ζ : ℕ → Step) : Lsum Rstep j ζ = (ZwalkN ζ j).2 := by
  simp [Lsum, ZwalkN, Rstep, Prod.snd_sum]

theorem Aset_Rstep_eq (n : ℕ) : Aset Rstep n = quadA n := by
  ext ζ
  simp only [Aset, quadA, Set.mem_ofPred_eq, Lsum_Rstep]

theorem Bset_Lstep_eq (n : ℕ) : Bset Lstep n = quadB n := by
  ext ζ
  simp only [Bset, quadB, Set.mem_ofPred_eq, Lsum_Lstep]

/-- **Lemma 3.10** (frozen form). For `s ≤ x`, `P̂_x[L̂(j) ≥ -s for all j] = U(s)/U(x)`. -/
theorem Phat_forever_ge_frozen (W : Weights) {x s : ℕ} (hs : s ≤ x) :
    Phat W.nu Lstep x {ζ : ℕ → Step | ∀ j, (x : ℤ) - s ≤ (x : ℤ) + (ZwalkN ζ j).1} =
      W.U (s : ℝ≥0) / W.U (x : ℝ≥0) := by
  have := Phat_forever_ge (q := W.nu) (lstep := Lstep) hs
  simp only [Lsum_Lstep] at this
  rw [this, U_natCast, U_natCast,
    ENNReal.ofReal_div_of_pos (lt_of_lt_of_le zero_lt_one (one_le_renewalU _))]

/-- **Lemma 3.12** (frozen form): `∑ₙ P̂_{(0,0)}[A_n ∩ B_n] = ∞`. -/
theorem tsum_Phat_quadA_inter_quadB (W : Weights) :
    ∑' n : ℕ, Phat W.nu Lstep 0 (quadA n ∩ quadB n) = ⊤ := by
  have := tsum_Phat_zero_A_inter_B (q := W.nu) (lstep := Lstep) (rstep := Rstep)
    (rstepData_nu W) W.η_pos (integrable_Rstep_moment W)
  simpa only [Aset_Rstep_eq, Bset_Lstep_eq] using this

end BipolarBusemann.Internal.Walk
