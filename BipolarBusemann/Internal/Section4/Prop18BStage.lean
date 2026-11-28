module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Quad
public import BipolarBusemann.Internal.Section4.Thm17One
public import BipolarBusemann.Internal.Section4.Lemma413UL

/-!
# `prop_1_8_iv`: the first upper-left edge of the quadrant walk after the first bead (packet B12b), part 2

For the quadrant walk `ζ'` in the cylinder of the first bead:

* `p18b_head_edge`: on `{ζ' ∈ cyl [east] ∩ B_1}`, the first edge of `UL` of every stage is the root edge `λ̂_0` (id `0`);
* `p18b_head_face`: on `{ζ' ∈ cyl u_{a,b} ∩ B_{a+b}}`, the first edge of `UL` of every stage of time `m ≥ b` is
  `λ̂_b` (id `b`), the first edge of the left boundary of the face `(a, b)`;
* `p18b_L_at_b`: the first coordinate of the walk at time `b` is `0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem p18b_range_map {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) {k : ℕ}
    (hk : k ≤ a + b) : (List.range k).map ζ = (t17U a b).take k := by
  apply List.ext_getElem
  · simp [t17U_length ha hb]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact hζ i (by rw [t17U_length ha hb]; simp at h1; omega)

theorem p18b_take_W {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℕ} (ht : t ≤ a - 1) :
    (t17U a b).take (b + t) =
      (List.replicate (b - 1) Step.east ++ [Step.face (b - 1) (a - 1)]) ++ List.replicate t Step.east := by
  have hl : (List.replicate (b - 1) Step.east ++ [Step.face (b - 1) (a - 1)]).length = b := by
    simp; omega
  have e : t17U a b = (List.replicate (b - 1) Step.east ++ [Step.face (b - 1) (a - 1)]) ++
      (List.replicate (a - 1) Step.east ++ [Step.east]) := by simp [t17U, t17W]
  rw [e, List.take_append, List.take_of_length_le (by omega), hl, show b + t - b = t by omega,
    List.take_append_of_le_length (by simp; omega), List.take_replicate, min_eq_left ht]

theorem p18b_stage_UL {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) {t : ℕ}
    (ht : t ≤ a - 1) : (stageN ζ (b + t)).UL = (List.range (t + 1)).map (b + ·) := by
  rw [stageN_eq_runSteps, p18b_range_map ha hb hζ (by omega), p18b_take_W ha hb ht]
  exact (t17_easts a b ha hb t ht).2.2.1

theorem p18b_L_at_b {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) :
    (ZwalkN ζ b).1 = 0 := by
  have h := BipolarBusemann.Internal.LocalLimit.ZwalkN_eq_partSum (w := t17U a b) (ζ := ζ) (by rw [BipolarBusemann.Infrastructure.Walk.mem_fixedCyl_iff]; exact hζ) b
    (by rw [t17U_length ha hb]; omega)
  rw [h]
  unfold t17U
  rw [BipolarBusemann.Internal.LocalLimit.partSum_append_of_le _ _ (by have := t17W_length ha hb; omega)]
  have := t17W_partSum_right (a := a) (b := b) (i := 0) ha hb (by omega)
  simpa using congrArg Prod.fst this

theorem p18b_head_face {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b)
    (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hB : ζ ∈ quadB (a + b)) :
    ∀ m, b ≤ m → (stageN ζ m).UL.head? = some b := by
  intro m hm
  by_cases hm1 : m < a + b
  · obtain ⟨t, rfl⟩ : ∃ t, m = b + t := ⟨m - b, by omega⟩
    rw [p18b_stage_UL ha hb hζ (by omega)]
    simp [List.range_succ_eq_map]
  · -- from the cut time on
    obtain ⟨d, rfl⟩ : ∃ d, m = (a + b) + d := ⟨m - (a + b), by omega⟩
    have hS := t17_st ha hb hζ hL hB
    have hz := hS.hz
    have hUR := hS.hUR
    have hs1 : stageN ζ (a + b) = (stageN ζ (a + b - 1)).stepEast := by
      have : a + b = (a + b - 1) + 1 := by omega
      rw [this]
      exact BipolarBusemann.Internal.Quadrant.stageN_succ_eq_stepEast hz
    have hUL1 : (stageN ζ (a + b)).UL = (List.range a).map (b + ·) ++ [(stageN ζ (a + b - 1)).E.length] := by
      rw [hs1]
      simp [KState.stepEast, hUR, hS.hUL]
    obtain ⟨Z, hZ, -⟩ := ul_stack ζ (a + b) d (fun m' h1 h2 => by
      have h3 := hB m' h1
      simpa [Lw1] using h3)
    rw [hZ, hUL1]
    have hlen : ((List.range a).map (b + ·) ++ [(stageN ζ (a + b - 1)).E.length]).length - 1 = a := by
      simp
    rw [hlen, List.take_append_of_le_length (by simp)]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp [List.range_succ_eq_map, List.take_succ_cons]

theorem p18b_head_edge {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl1) (hB : ζ ∈ quadB 1) :
    ∀ m, (stageN ζ m).UL.head? = some 0 := by
  have hz : ζ 0 = Step.east := by simpa using hζ 0 (by simp)
  have hs1 : stageN ζ 1 = (stageN ζ 0).stepEast := stageN_succ_eq_stepEast hz
  have hUL1 : (stageN ζ 1).UL = [0, 1] := by
    rw [hs1]
    simp [KState.stepEast, stageN, KState.init]
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [stageN, KState.init]
  · obtain ⟨d, rfl⟩ : ∃ d, m = 1 + d := ⟨m - 1, by omega⟩
    obtain ⟨Z, hZ, -⟩ := ul_stack ζ 1 d (fun m' h1 h2 => by
      have h3 := hB m' h1
      simpa [Lw1] using h3)
    rw [hZ, hUL1]
    simp

end BipolarBusemann.Internal.Section4

end
