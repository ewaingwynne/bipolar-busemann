module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawProb

/-!
# The law of `Ẑ` (packet B4): the algebra of the first-piece recursion

The target value is `ZlQL W w = ν(w) · U(l_n) · 1{l ≥ 0}` (`l_j` the first coordinate of the `j`-th partial sum of
`w`), the right hand side of `IsQuadrantLaw W 0`.  `zl_qsum_eq` is the algebraic heart: if the probabilities of the
cylinders of `Ẑ` for the shorter words `w.drop (a+1)` equal `ZlQL`, then

`P (ZlD0 w) + ∑_{a < n} P (ZlAev w a) · ZlQL (w.drop (a+1)) = ZlQL w`,

by the B-comb identity (`bcomb_identity`) and the bijection between admissible up-steps and levels.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Quadrant MeasureTheory
open BipolarBusemann.Internal.Walk (Lstep Rstep)
open scoped ENNReal NNReal

open Classical in
/-- The prefix law of the quadrant walk started at `0`: `ν(w) U(l_n) 1{l ≥ 0}`. -/
noncomputable def ZlQL (W : Weights) (w : List Step) : ℝ≥0∞ :=
  if ZlNN w then zl_wprod W w * W.U (((partSum w w.length).1.toNat : ℕ) : ℝ≥0) else 0

theorem zl_step_vec_fst_le (s : Step) : s.vec.1 ≤ 1 := by
  cases s <;> simp [Step.vec]

theorem zl_step_eq_east_of_fst {s : Step} (h : s.vec.1 = 1) : s = Step.east := by
  cases s with
  | east => rfl
  | face x y => simp [Step.vec] at h; omega

theorem zl_wprod_split (W : Weights) {w : List Step} {a : ℕ} {s : Step} (h : w[a]? = some s) :
    zl_wprod W w = zl_wprod W (w.take a) * (W.nu {s} * zl_wprod W (w.drop (a + 1))) := by
  conv_lhs => rw [← List.take_append_drop a w, zl_drop_eq_cons h]
  simp [zl_wprod, List.prod_append]

theorem zl_nu_east_eq (W : Weights) : (W.nu.map Lstep) {1} = W.nu {Step.east} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Lstep]
  exact ⟨zl_step_eq_east_of_fst, fun h => by rw [h]; rfl⟩

theorem zl_nu_lt_eq (W : Weights) (k : ℤ) :
    W.nu {s | Lstep s < -k} = (W.nu.map Lstep) (Set.Iic (-(k + 1))) := by
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
  omega

theorem ZlNN_zero (w : List Step) : (partSum w 0).1 = 0 := by simp [partSum]

/-- Conditions of a nonzero term versus membership in the admissible set. -/
theorem zl_cond_iff (w : List Step) {a : ℕ} (ha : a < w.length) :
    ((w[a]? = some Step.east ∧ ∀ j ≤ a, 0 ≤ (partSum w j).1) ∧ ZlNN (w.drop (a + 1))) ↔
      (a ∈ combIdx (fun j => (partSum w j).1) w.length ∧ ZlNN w) := by
  have hs : w[a]? = some w[a] := List.getElem?_eq_getElem ha
  have hstep : ∀ s, w[a]? = some s → (partSum w (a + 1)).1 = (partSum w a).1 + s.vec.1 := by
    intro s h; rw [zl_partSum_succ' h]; rfl
  have hsplit : ∀ i, i ≤ (w.drop (a + 1)).length →
      (partSum w (a + 1 + i)).1 = (partSum w (a + 1)).1 + (partSum (w.drop (a + 1)) i).1 := by
    intro i _; rw [zl_partSum_add']; rfl
  have hlen : (w.drop (a + 1)).length = w.length - (a + 1) := by simp
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have e1 := hstep _ h1
    simp only [Step.vec] at e1
    have hnn : (0 : ℤ) ≤ (partSum w a).1 := h2 a le_rfl
    refine ⟨mem_combIdx.2 ⟨ha, by omega, fun j hj hj' => ?_⟩, fun j hj => ?_⟩
    · have := hsplit (j - (a + 1)) (by omega)
      rw [show a + 1 + (j - (a + 1)) = j by omega] at this
      have h4 := h3 (j - (a + 1)) (by omega)
      omega
    · by_cases hja : j ≤ a
      · exact h2 j hja
      · have := hsplit (j - (a + 1)) (by omega)
        rw [show a + 1 + (j - (a + 1)) = j by omega] at this
        have h4 := h3 (j - (a + 1)) (by omega)
        omega
  · rintro ⟨hm, hnn⟩
    obtain ⟨-, h1, h2⟩ := mem_combIdx.1 hm
    have e1 := hstep _ hs
    have hfst : w[a].vec.1 = 1 := by omega
    refine ⟨⟨by rw [hs, zl_step_eq_east_of_fst hfst], fun j hj => hnn j (by omega)⟩, fun j hj => ?_⟩
    have := hsplit j (by omega)
    have h4 := h2 (a + 1 + j) (by omega) (by omega)
    omega

open Classical in
theorem zl_term_eq (W : Weights) (w : List Step) {a : ℕ} (ha : a < w.length) :
    W.lawN (ZlAev w a) * ZlQL W (w.drop (a + 1)) =
      if (a ∈ combIdx (fun j => (partSum w j).1) w.length ∧ ZlNN w) then
        ((W.nu.map Lstep) {1})⁻¹ * zl_wprod W w *
          ((W.nu.map Lstep) (Set.Iic (-((partSum w a).1 + 1))) *
            ENNReal.ofReal (Fluct.renewalU (W.nu.map Lstep)
              ((partSum w w.length).1 - ((partSum w a).1 + 1)).toNat))
      else 0 := by
  haveI := BipolarBusemann.Internal.Walk.instSkipFreeStepLawNuMap W
  rw [zl_prob_Aev, ZlQL]
  by_cases hc : (a ∈ combIdx (fun j => (partSum w j).1) w.length ∧ ZlNN w)
  · obtain ⟨⟨c1, c1'⟩, c2⟩ := (zl_cond_iff w ha).2 hc
    rw [if_pos ⟨c1, c1'⟩, if_pos c2, if_pos hc]
    have hs : w[a]? = some Step.east := c1
    have hw := zl_wprod_split W hs
    have hm : (w.drop (a + 1)).length = w.length - (a + 1) := by simp
    have hsum : (partSum (w.drop (a + 1)) (w.drop (a + 1)).length).1 =
        (partSum w w.length).1 - ((partSum w a).1 + 1) := by
      have h1 := zl_partSum_add' w (a + 1) (w.drop (a + 1)).length
      rw [show a + 1 + (w.drop (a + 1)).length = w.length by omega] at h1
      have h2 := zl_partSum_succ' hs
      have : (partSum w (a + 1)).1 = (partSum w a).1 + 1 := by rw [h2]; rfl
      have h3 := congrArg Prod.fst h1
      simp only [Prod.fst_add] at h3
      omega
    rw [hsum, zl_nu_lt_eq, BipolarBusemann.Internal.Walk.U_natCast, hw, ← zl_nu_east_eq]
    have h0 : (W.nu.map Lstep) {1} ≠ 0 := SkipFreeStepLaw.pos_one.ne'
    have h1 : (W.nu.map Lstep) {1} ≠ ⊤ := measure_ne_top _ _
    have hinv : ((W.nu.map Lstep) {1})⁻¹ * (W.nu.map Lstep) {1} = 1 := ENNReal.inv_mul_cancel h0 h1
    have key : ((W.nu.map Lstep) {1})⁻¹ * (zl_wprod W (w.take a) * ((W.nu.map Lstep) {1} *
        zl_wprod W (w.drop (a + 1)))) = zl_wprod W (w.take a) * zl_wprod W (w.drop (a + 1)) := by
      calc _ = (((W.nu.map Lstep) {1})⁻¹ * (W.nu.map Lstep) {1}) *
            (zl_wprod W (w.take a) * zl_wprod W (w.drop (a + 1))) := by ring
        _ = _ := by rw [hinv, one_mul]
    rw [key]
    ring
  · rw [if_neg hc]
    by_cases c1 : (w[a]? = some Step.east ∧ ∀ j ≤ a, 0 ≤ (partSum w j).1)
    · rw [if_pos c1]
      have c2 : ¬ ZlNN (w.drop (a + 1)) := fun c2 => hc ((zl_cond_iff w ha).1 ⟨c1, c2⟩)
      rw [if_neg c2]; simp
    · rw [if_neg c1]; simp

open Classical in
/-- **Algebra of the first-piece recursion.**  By the B-comb identity. -/
theorem zl_qsum_eq (W : Weights) (w : List Step)
    (IH : ∀ a ∈ Finset.range w.length,
      W.lawN (ZlZEv (w.drop (a + 1))) = ZlQL W (w.drop (a + 1))) :
    W.lawN (ZlD0 w) + ∑ a ∈ Finset.range w.length,
      W.lawN (ZlAev w a) * W.lawN (ZlZEv (w.drop (a + 1))) = ZlQL W w := by
  haveI := BipolarBusemann.Internal.Walk.instSkipFreeStepLawNuMap W
  have e : ∑ a ∈ Finset.range w.length, W.lawN (ZlAev w a) * W.lawN (ZlZEv (w.drop (a + 1))) =
      ∑ a ∈ Finset.range w.length,
        (if (a ∈ combIdx (fun j => (partSum w j).1) w.length ∧ ZlNN w) then
          ((W.nu.map Lstep) {1})⁻¹ * zl_wprod W w *
            ((W.nu.map Lstep) (Set.Iic (-((partSum w a).1 + 1))) *
              ENNReal.ofReal (Fluct.renewalU (W.nu.map Lstep)
                ((partSum w w.length).1 - ((partSum w a).1 + 1)).toNat)) else 0) :=
    Finset.sum_congr rfl fun a ha => by
      rw [IH a ha]; exact zl_term_eq W w (Finset.mem_range.1 ha)
  rw [zl_prob_D0, e]
  by_cases hN : ZlNN w
  · simp only [hN, and_true, if_true]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun a ha => Finset.mem_range.2 (mem_combIdx.1 ha).1), ← Finset.mul_sum]
    have hb := bcomb_identity (p := W.nu.map Lstep) (fun j => (partSum w j).1) w.length
      (ZlNN_zero w) hN (fun j hj => by
        have hs : w[j]? = some w[j] := List.getElem?_eq_getElem hj
        show (partSum w (j + 1)).1 ≤ (partSum w j).1 + 1
        rw [zl_partSum_succ' hs, Prod.fst_add]
        have := zl_step_vec_fst_le w[j]
        omega)
    rw [ZlQL, if_pos hN, BipolarBusemann.Internal.Walk.U_natCast]
    have h0 : (W.nu.map Lstep) {1} ≠ 0 := SkipFreeStepLaw.pos_one.ne'
    have h1 : (W.nu.map Lstep) {1} ≠ ⊤ := measure_ne_top _ _
    have hinv : ((W.nu.map Lstep) {1})⁻¹ * (W.nu.map Lstep) {1} = 1 := ENNReal.inv_mul_cancel h0 h1
    set ν₁ := (W.nu.map Lstep) {1}
    set S := ∑ a ∈ combIdx (fun j => (partSum w j).1) w.length,
      (W.nu.map Lstep) (Set.Iic (-((partSum w a).1 + 1))) *
        ENNReal.ofReal (Fluct.renewalU (W.nu.map Lstep)
          ((partSum w w.length).1 - ((partSum w a).1 + 1)).toNat) with hS
    set Un := ENNReal.ofReal (Fluct.renewalU (W.nu.map Lstep) (partSum w w.length).1.toNat)
    have hK : ν₁⁻¹ * zl_wprod W w * ν₁ = zl_wprod W w := by
      calc _ = (ν₁⁻¹ * ν₁) * zl_wprod W w := by ring
        _ = _ := by rw [hinv, one_mul]
    calc zl_wprod W w + ν₁⁻¹ * zl_wprod W w * S
        = ν₁⁻¹ * zl_wprod W w * ν₁ + ν₁⁻¹ * zl_wprod W w * S := by rw [hK]
      _ = ν₁⁻¹ * zl_wprod W w * (ν₁ + S) := by ring
      _ = ν₁⁻¹ * zl_wprod W w * (ν₁ * Un) := by rw [hb]
      _ = (ν₁⁻¹ * zl_wprod W w * ν₁) * Un := by ring
      _ = zl_wprod W w * Un := by rw [hK]
  · have hz : ∀ a ∈ Finset.range w.length, (if (a ∈ combIdx (fun j => (partSum w j).1) w.length ∧ ZlNN w) then
        ((W.nu.map Lstep) {1})⁻¹ * zl_wprod W w *
          ((W.nu.map Lstep) (Set.Iic (-((partSum w a).1 + 1))) *
            ENNReal.ofReal (Fluct.renewalU (W.nu.map Lstep)
              ((partSum w w.length).1 - ((partSum w a).1 + 1)).toNat)) else 0) = 0 := by
      intro a _; simp [hN]
    rw [Finset.sum_eq_zero hz, ZlQL, if_neg hN]; simp [hN]

end BipolarBusemann.Internal.Section4

end
