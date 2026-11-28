module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionSep

/-!
# Slice structure (packet SS), finiteness, part 1: path colourings with a prescribed arc

`stage_path_coloring_of_arc` is `stage_path_coloring_arc` (`SliceRegionColor`) with the arc `A` of the outer
cycle given: any walk `A` along the outer cycle joining the two ends of the path may be used.  This lets two
paths ending at the same vertex use arcs that differ by a prescribed piece of the outer cycle
(`SliceRegionFinMain`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

open Classical in
/-- **The colouring of a simple path of a stage between two outer vertices, for a given arc.** -/
theorem stage_path_coloring_of_arc {s : KState} (h : Good s) (q v : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, q i < s.E.length ∧ (s.edge (q i)).tail = v i ∧ (s.edge (q i)).head = v (i + 1))
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {L1 A L2 : List ℕ} {a b : ℕ} (hO : s.outerCycle = L1 ++ A ++ L2) (hwA : Walk s a A b)
    (hab : (a = v 0 ∧ b = v n) ∨ (a = v n ∧ b = v 0)) :
    ∃ g : ℕ → ZMod 2,
      (∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ (Finset.range n).image q then 1 else 0) ∧
      (∀ D D' : Fin (2 * s.E.length), (phiOf h).SameCycle D D' →
        g D.1 + (if D.1 ∈ A then 1 else 0) = g D'.1 + (if D'.1 ∈ A then 1 else 0)) ∧
      (∀ D D' : Fin (2 * s.E.length), D.1 ∉ s.outerCycle → (phiOf h).SameCycle D D' → g D.1 = g D'.1) ∧
      (∀ i, i + 1 < n → g (2 * q (i + 1)) = g (2 * q i)) := by
  set P := (List.range n).map (fun i => 2 * q i) with hP
  have hwP := fw_path_walk (s := s) q v n (fun i hi => (hq i hi).2)
  have hqinj : ∀ i < n, ∀ j < n, q i = q j → i = j := by
    intro i hi j hj hij
    refine hinj i (by omega) j (by omega) ?_
    rw [← (hq i hi).2.1, ← (hq j hj).2.1, hij]
  have hPnd : P.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    exact hqinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) (by omega)
  have hPlt : ∀ d ∈ P, d < 2 * s.E.length := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have := (hq i (List.mem_range.mp hi)).1; omega
  have hAsub : ∀ d ∈ A, d ∈ s.outerCycle := by
    intro d hd; rw [hO]; simp [hd]
  have hAnd : A.Nodup := by
    have := outerCycle_nodup h
    rw [hO] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  have hAlt : ∀ d ∈ A, d < 2 * s.E.length := fun d hd =>
    CycPart.lt_of_cyc h.perm (outerCycle_mem_cycles s) (hAsub d hd)
  have hvb : ∀ v0 : ℕ, (∑ d ∈ Finset.range (2 * s.E.length),
      if s.vt d = v0 then sliceCst ((Finset.range n).image q) A d else 0) = 0 := by
    intro v0
    have e : ∀ d ∈ Finset.range (2 * s.E.length),
        (if s.vt d = v0 then sliceCst ((Finset.range n).image q) A d else 0) =
        (if s.vt d = v0 then ((if d ∈ P then 1 else 0) + (if d ^^^ 1 ∈ P then 1 else 0) : ZMod 2) else 0) +
        (if s.vt d = v0 then ((if d ∈ A then 1 else 0) + (if d ^^^ 1 ∈ A then 1 else 0) : ZMod 2) else 0) := by
      intro d _
      unfold sliceCst
      rw [pathCst_eq q n d]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, walk_parity hPnd hPlt hwP v0,
      walk_parity hAnd hAlt hwA v0]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linear_combination ((if v 0 = v0 then (1 : ZMod 2) else 0) + (if v n = v0 then 1 else 0)) * h2
    · linear_combination ((if v 0 = v0 then (1 : ZMod 2) else 0) + (if v n = v0 then 1 else 0)) * h2
  obtain ⟨g, hP1, hP2⟩ := stage_coloring h ((Finset.range n).image q) A hvb
  refine ⟨g, hP1, hP2, fun D D' hD hDD => ?_, fun i hi => ?_⟩
  · have hD' : D'.1 ∉ s.outerCycle := fun hh =>
      hD (CycPart.mem_of_sameCycle h.perm (outerCycle_mem_cycles s) hh hDD.symm)
    have := hP2 D D' hDD
    rw [ite_eq_right (fun hh => hD (hAsub _ hh)), ite_eq_right (fun hh => hD' (hAsub _ hh)), add_zero,
      add_zero] at this
    exact this
  · have hi1 := hq (i + 1) hi
    have hi0 := hq i (by omega)
    have hl1 : 2 * q (i + 1) < 2 * s.E.length := by omega
    have hl2 : 2 * q i + 1 < 2 * s.E.length := by omega
    have hγ : q i ∈ (Finset.range n).image q :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    have hvert := coloring_vertex h hP1 hP2 (D1 := ⟨2 * q (i + 1), hl1⟩) (D2 := ⟨2 * q i + 1, hl2⟩)
      (by intro hh; have := congrArg Fin.val hh; simp at this; omega)
      (by change s.vt (2 * q (i + 1)) = s.vt (2 * q i + 1); rw [vt_fwd, vt_bwd, hi1.2.1, hi0.2.2])
      (by change (2 * q i + 1) / 2 ∈ _; rw [show (2 * q i + 1) / 2 = q i by omega]; exact hγ)
      (by
        intro D hD hDγ
        have hD' : s.vt D.1 = v (i + 1) := by rw [hD]; change s.vt (2 * q (i + 1)) = _; rw [vt_fwd, hi1.2.1]
        obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hDγ
        have hj' := Finset.mem_range.mp hj
        rcases Nat.even_or_odd' D.1 with ⟨k, hk | hk⟩
        · left
          have hkq : k = q j := by omega
          rw [hk, vt_fwd, hkq, (hq j hj').2.1] at hD'
          have := hinj j (by omega) (i + 1) (by omega) hD'
          apply Fin.ext; change D.1 = 2 * q (i + 1); rw [hk, hkq, this]
        · right
          have hkq : k = q j := by omega
          rw [hk, vt_bwd, hkq, (hq j hj').2.2] at hD'
          have := hinj (j + 1) (by omega) (i + 1) (by omega) hD'
          have hji : j = i := by omega
          apply Fin.ext; change D.1 = 2 * q i + 1; rw [hk, hkq, hji])
      (by
        intro D hD
        by_contra hsw
        have hD' : s.vt D.1 = v (i + 1) := by rw [hD]; change s.vt (2 * q (i + 1)) = _; rw [vt_fwd, hi1.2.1]
        have := outer_infix_switch h hO hwA D hsw
        rw [hD'] at this
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases this with h1 | h1
          · have := hinj (i + 1) (by omega) 0 (by omega) h1; omega
          · have := hinj (i + 1) (by omega) n le_rfl h1; omega
        · rcases this with h1 | h1
          · have := hinj (i + 1) (by omega) n le_rfl h1; omega
          · have := hinj (i + 1) (by omega) 0 (by omega) h1; omega)
    have h1 := hP1 (2 * q i) (by omega)
    rw [xor1_even, show 2 * q i / 2 = q i by omega, ite_eq_left hγ] at h1
    have hv' : g (2 * q i + 1) = g (2 * q (i + 1)) + 1 := hvert
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h1 - hv' - (g (2 * q i)) * h2

end BipolarBusemann.Internal.Section4

end
