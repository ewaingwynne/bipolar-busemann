module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanPlane

/-!
# Parity of the symmetric difference of two chains with common ends (packet B2b, Jordan fact, part 2)

Two finite directed chains of edges (`hd`/`tl`: head and tail vertices) with the same start and the
same end have symmetric difference with even incidence at every vertex (`even_symmDiff_chains`).
-/

@[expose] public section

namespace BipolarBusemann

theorem telescope_zmod2 (f : ℕ → ZMod 2) (p : ℕ) :
    ∑ i ∈ Finset.range p, (f (i + 1) + f i) = f p + f 0 := by
  induction p with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have := CharTwo.add_self_eq_zero (f p)
    linear_combination this

theorem sum_symmDiff_zmod2 {α : Type*} [DecidableEq α] (A B : Finset α) (g : α → ZMod 2) :
    ∑ e ∈ symmDiff A B, g e = ∑ e ∈ A, g e + ∑ e ∈ B, g e := by
  have h1 : ∑ e ∈ A, g e = ∑ e ∈ A \ B, g e + ∑ e ∈ A ∩ B, g e := by
    rw [← Finset.sum_inter_add_sum_sdiff A B g]; ring
  have h2 : ∑ e ∈ B, g e = ∑ e ∈ B \ A, g e + ∑ e ∈ A ∩ B, g e := by
    rw [Finset.inter_comm, ← Finset.sum_inter_add_sum_sdiff B A g]; ring
  have h3 : ∑ e ∈ symmDiff A B, g e = ∑ e ∈ A \ B, g e + ∑ e ∈ B \ A, g e := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.sum_union disjoint_sdiff_sdiff]
  rw [h3, h1, h2]
  have := CharTwo.add_self_eq_zero (∑ e ∈ A ∩ B, g e)
  linear_combination -this

open Classical in
/-- Two finite chains of edges with the same start vertex and the same end vertex have a symmetric
difference with even incidence at every vertex. -/
theorem even_symmDiff_chains {V : Type*} (hd tl : ℤ → V) (a b : ℕ → ℤ) (p q : ℕ) (ya yb : ℕ → V)
    (hap : ∀ i < p, hd (a i) = ya i ∧ tl (a i) = ya (i + 1))
    (hbq : ∀ i < q, hd (b i) = yb i ∧ tl (b i) = yb (i + 1))
    (hia : ∀ i < p, ∀ j < p, a i = a j → i = j) (hib : ∀ i < q, ∀ j < q, b i = b j → i = j)
    (h0 : ya 0 = yb 0) (hend : ya p = yb q) (x : V) :
    ∑ e ∈ symmDiff ((Finset.range p).image a) ((Finset.range q).image b),
      ((if tl e = x then (1 : ZMod 2) else 0) + if hd e = x then 1 else 0) = 0 := by
  rw [sum_symmDiff_zmod2]
  have hA : ∑ e ∈ (Finset.range p).image a,
      ((if tl e = x then (1 : ZMod 2) else 0) + if hd e = x then 1 else 0) =
      (if ya p = x then (1 : ZMod 2) else 0) + if ya 0 = x then 1 else 0 := by
    rw [Finset.sum_image (fun i hi j hj h => hia i (Finset.mem_range.mp hi) j
      (Finset.mem_range.mp hj) h)]
    rw [← telescope_zmod2 (fun i => if ya i = x then (1 : ZMod 2) else 0) p]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨h1, h2⟩ := hap i (Finset.mem_range.mp hi)
    rw [h1, h2]
  have hB : ∑ e ∈ (Finset.range q).image b,
      ((if tl e = x then (1 : ZMod 2) else 0) + if hd e = x then 1 else 0) =
      (if yb q = x then (1 : ZMod 2) else 0) + if yb 0 = x then 1 else 0 := by
    rw [Finset.sum_image (fun i hi j hj h => hib i (Finset.mem_range.mp hi) j
      (Finset.mem_range.mp hj) h)]
    rw [← telescope_zmod2 (fun i => if yb i = x then (1 : ZMod 2) else 0) q]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨h1, h2⟩ := hbq i (Finset.mem_range.mp hi)
    rw [h1, h2]
  rw [hA, hB, hend, h0]
  have := CharTwo.add_self_eq_zero (if yb q = x then (1 : ZMod 2) else 0)
  have h2 := CharTwo.add_self_eq_zero (if yb 0 = x then (1 : ZMod 2) else 0)
  linear_combination this + h2


end BipolarBusemann

end
