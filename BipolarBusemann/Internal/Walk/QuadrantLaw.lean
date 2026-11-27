/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Unique
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.Quadrant.IsQuadrantLaw

/-!
# `IsQuadrantLaw` versus the generic prefix densities `wordDens`

For every `W : Weights`, `x : ℕ` and word `L : List Step`, the right-hand side of the frozen
`IsQuadrantLaw` equals the generic word density `wordDens W.nu Lstep x` of the word
`i ↦ L[i]` (`rhs_eq_wordDens`), and the frozen cylinder `{ζ | ∀ i < L.length, ζ i = L[i]}` is the
generic `cylW`.  Consequently the conditioned law `Phat W.nu Lstep x` satisfies `IsQuadrantLaw`
(`isQuadrantLaw_Phat`) and is the unique such probability measure
(`existsUnique_isQuadrantLaw`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.CondWalk

/-- The word `i ↦ L[i]` of the list `L`. -/
def listWord (L : List Step) : Fin L.length → Step := fun i => L[i]

theorem partSum_fst_eq (L : List Step) (j : ℕ) (hj : j ≤ L.length) :
    (partSum L j).1 = ∑ i ∈ Finset.range j, Lstep (L.getD i .east) := by
  induction j with
  | zero => simp [partSum]
  | succ j ih =>
    have hj' : j < L.length := hj
    have e : partSum L (j + 1) = partSum L j + L[j].vec := by
      simp only [partSum, List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [e, Prod.fst_add, ih hj'.le, Finset.sum_range_succ, List.getD_eq_getElem _ _ hj']
    rfl

theorem partSum_eq_wordSum (L : List Step) {j : ℕ} (hj : j ≤ L.length) :
    (partSum L j).1 = wordSum Lstep j (listWord L) := by
  rw [partSum_fst_eq L j hj]
  have := Lsum_eq_wordSum (lstep := Lstep) (n := L.length) hj (fun i => L.getD i .east)
  unfold Lsum at this
  rw [this]
  congr 1
  funext i
  simp [listWord]

theorem cylW_listWord (L : List Step) :
    cylW (listWord L) = {ζ : ℕ → Step | ∀ i (h : i < L.length), ζ i = L[i]} := by
  ext ζ
  simp only [cylW, listWord, Set.mem_ofPred_eq]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

theorem prod_nu_eq (W : Weights) (L : List Step) :
    (L.map fun s => W.nu {s}).prod = ∏ i : Fin L.length, W.nu {listWord L i} := by
  conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.prod_ofFn]
  rfl

/-- The right-hand side of the frozen `IsQuadrantLaw` is the generic word density. -/
theorem rhs_eq_wordDens (W : Weights) (x : ℕ) (L : List Step) :
    (if ∀ j ≤ L.length, 0 ≤ (x : ℤ) + (partSum L j).1 then
      (L.map fun s => W.nu {s}).prod *
        (W.U (((x : ℤ) + (partSum L L.length).1).toNat : ℝ≥0) / W.U (x : ℝ≥0))
    else 0) = wordDens W.nu Lstep x (listWord L) := by
  unfold wordDens
  rw [mul_ite, mul_zero, prod_nu_eq]
  have hc : (∀ j ≤ L.length, 0 ≤ (x : ℤ) + (partSum L j).1) ↔
      ∀ j ≤ L.length, 0 ≤ (x : ℤ) + wordSum Lstep j (listWord L) :=
    forall_congr' fun j => imp_congr_right fun hj => by rw [partSum_eq_wordSum L hj]
  split_ifs with h1 h2 h2
  · rw [partSum_eq_wordSum L le_rfl, U_natCast, U_natCast,
      ENNReal.ofReal_div_of_pos (lt_of_lt_of_le zero_lt_one (one_le_renewalU _))]
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

section

variable (W : Weights) (x : ℕ)

theorem isQuadrantLaw_Phat : IsQuadrantLaw W x (Phat W.nu Lstep x) := by
  intro L
  rw [← cylW_listWord, Phat_cylW, rhs_eq_wordDens]

theorem cyl_eq_set {n : ℕ} (u : ℕ → Step) :
    cyl n u = {ζ : ℕ → Step | ∀ i (h : i < (List.ofFn fun i : Fin n => u i).length),
      ζ i = (List.ofFn fun i : Fin n => u i)[i]} := by
  ext ζ
  simp [cyl]

/-- **Existence and uniqueness of the quadrant law** (Definition 3.1 / (3.3)-(3.4)). -/
theorem existsUnique_isQuadrantLaw :
    ∃! μ : Measure (ℕ → Step), IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ := by
  refine ⟨Phat W.nu Lstep x, ⟨inferInstance, isQuadrantLaw_Phat W x⟩, ?_⟩
  rintro μ ⟨hμ, hq⟩
  have := hμ
  have : Nonempty Step := ⟨.east⟩
  refine ext_of_cyl fun n u => ?_
  rw [cyl_eq_set, hq, isQuadrantLaw_Phat W x]

end

end BipolarBusemann.Internal.Walk
