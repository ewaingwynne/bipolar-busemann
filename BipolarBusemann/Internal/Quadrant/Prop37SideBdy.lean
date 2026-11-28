/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideKSub
public import BipolarBusemann.Internal.KMSW.QIsQMain

/-!
# Prop 3.7, geometry, step 7: the external face of a bead as a `φ`-run (packet G5b; S37.6)

At a cut stage `m` the external cycle is `fwd(UL) ++ bwd(rev LR)`.  For `K : KIso (stageN ζ m) M` and the
dart `y` with `K.e y = 2 UL[0]`:
* `phi_outer_val`: the face successor of an external dart is the next entry of `outerCycle`;
* `run_left`: `K.e (φ^i y) = 2 UL[i]` for `i < |UL|`;
* `run_right`: `K.e ((φ⁻¹)^(j+1) y) = 2 LR[j] + 1` for `j < |LR|`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem phi_outer_val (K : KIso (stageN ζ m) M) (z : Fin N)
    (hz : (K.e z).1 ∈ (stageN ζ m).outerCycle) :
    (stageN ζ m).outerCycle[((stageN ζ m).outerCycle.idxOf (K.e z).1 + 1) %
        (stageN ζ m).outerCycle.length]? = some (K.e (M.toCombinatorialMap.faceSucc z)).1 := by
  have h := K.phi z
  unfold KState.phi? at h
  have hf : (stageN ζ m).cycles.find? (fun c => decide ((K.e z).1 ∈ c)) =
      some (stageN ζ m).outerCycle := by
    unfold KState.cycles
    rw [List.find?_cons_of_pos (by simpa using hz)]
  rw [hf] at h
  simp only [Option.bind_some] at h
  rw [← h]
  rw [List.head?_drop]

/-- Entries of the external cycle at a cut stage. -/
theorem outerCycle_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) :
    (stageN ζ m).outerCycle =
      (stageN ζ m).UL.map (2 * ·) ++ ((stageN ζ m).LR.reverse.map (2 * · + 1)) := by
  obtain ⟨-, hUR, hLL, -⟩ := lemma_3_8_second hL hA
  simp [KState.outerCycle, hUR, hLL]

theorem outerCycle_nodup_stage (ζ : ℕ → Step) (m : ℕ) : (stageN ζ m).outerCycle.Nodup :=
  KState.outerCycle_nodup' (KState.good_stageN ζ m)

/-- The left boundary darts form the run `φ^i y`. -/
theorem run_left (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (K : KIso (stageN ζ m) M)
    (hUL : 0 < (stageN ζ m).UL.length) {y : Fin N}
    (hy : (K.e y).1 = 2 * (stageN ζ m).UL[0]) :
    ∀ i (hi : i < (stageN ζ m).UL.length),
      (K.e ((M.toCombinatorialMap.faceSucc)^[i] y)).1 = 2 * (stageN ζ m).UL[i] := by
  have hoc := outerCycle_cut hL hA (m := m)
  have hnd := outerCycle_nodup_stage ζ m
  intro i
  induction i with
  | zero => intro _; exact hy
  | succ i ih =>
    intro hi
    have hi' : i < (stageN ζ m).UL.length := by omega
    have hz := ih hi'
    set z := (M.toCombinatorialMap.faceSucc)^[i] y with hzdef
    have hlenoc : (stageN ζ m).outerCycle.length =
        (stageN ζ m).UL.length + (stageN ζ m).LR.length := by rw [hoc]; simp
    have hi1 : i < (stageN ζ m).outerCycle.length := by omega
    have hget : (stageN ζ m).outerCycle[i]'hi1 = 2 * (stageN ζ m).UL[i] := by
      simp only [hoc, List.getElem_append_left, List.getElem_map, hi', List.length_map]
    have hidx : (stageN ζ m).outerCycle.idxOf (K.e z).1 = i := by
      rw [hz, ← hget]; exact hnd.idxOf_getElem i hi1
    have hmem : (K.e z).1 ∈ (stageN ζ m).outerCycle := by
      rw [hz, ← hget]; exact List.getElem_mem hi1
    have h1 := phi_outer_val K z hmem
    rw [hidx] at h1
    have hlt : i + 1 < (stageN ζ m).outerCycle.length := by omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    have hget2 : (stageN ζ m).outerCycle[i + 1]'hlt = 2 * (stageN ζ m).UL[i + 1] := by
      simp only [hoc, List.getElem_append_left, List.getElem_map, hi, List.length_map]
    rw [List.getElem?_eq_getElem hlt, hget2] at h1
    have := Option.some.inj h1
    rw [Function.iterate_succ_apply']
    exact this.symm

/-- Going back one step along the external cycle. -/
theorem back_step (K : KIso (stageN ζ m) M) {z w : Fin N}
    (hzw : M.toCombinatorialMap.faceSucc z = w) (hz : (K.e z).1 ∈ (stageN ζ m).outerCycle)
    {c : ℕ} (hc : c < (stageN ζ m).outerCycle.length)
    (hw : (K.e w).1 = (stageN ζ m).outerCycle[c]) :
    (K.e z).1 = (stageN ζ m).outerCycle[if c = 0 then (stageN ζ m).outerCycle.length - 1 else c - 1]'(by
      split_ifs <;> omega) := by
  have hnd := outerCycle_nodup_stage ζ m
  have h1 := phi_outer_val K z hz
  rw [hzw] at h1
  set oc := (stageN ζ m).outerCycle with hoc
  set q := oc.idxOf (K.e z).1 with hq
  have hql : q < oc.length := List.idxOf_lt_length_of_mem hz
  have hqz : oc[q]'hql = (K.e z).1 := List.getElem_idxOf hql
  have hmod : (q + 1) % oc.length < oc.length := Nat.mod_lt _ (by omega)
  rw [List.getElem?_eq_getElem hmod, hw] at h1
  have h2 : oc[(q + 1) % oc.length]'hmod = oc[c]'hc := Option.some.inj h1
  have h3 : (q + 1) % oc.length = c := (hnd.getElem_inj_iff).mp h2
  have hqc : q = (if c = 0 then oc.length - 1 else c - 1) := by
    by_cases hlt : q + 1 < oc.length
    · rw [Nat.mod_eq_of_lt hlt] at h3
      rw [if_neg (by omega)]; omega
    · have : q + 1 = oc.length := by omega
      rw [this, Nat.mod_self] at h3
      rw [if_pos h3.symm]; omega
  rw [← hqz]
  congr 1

theorem isOuter_symm_faceSucc {w : Fin N} (h : M.IsOuter w) :
    M.IsOuter (M.toCombinatorialMap.faceSucc.symm w) := by
  change M.toCombinatorialMap.faceSucc.SameCycle M.outer _
  change M.toCombinatorialMap.faceSucc.SameCycle M.outer w at h
  have : M.toCombinatorialMap.faceSucc.SameCycle M.outer
      (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.faceSucc.symm w)) := by simpa using h
  exact (Equiv.Perm.sameCycle_apply_right).mp this

/-- The external darts before `y` are the run `(φ⁻¹)^(j+1) y`, read backwards along `outerCycle`. -/
theorem run_back (K : KIso (stageN ζ m) M) {y : Fin N}
    (hlen : 0 < (stageN ζ m).outerCycle.length)
    (hy : (K.e y).1 = (stageN ζ m).outerCycle[0]) :
    ∀ j (hj : j < (stageN ζ m).outerCycle.length),
      (K.e ((M.toCombinatorialMap.faceSucc.symm)^[j + 1] y)).1 =
        (stageN ζ m).outerCycle[(stageN ζ m).outerCycle.length - 1 - j]'(by omega) := by
  have hyo : M.IsOuter y := (outer_iff_mem K y).mpr (by rw [hy]; exact List.getElem_mem hlen)
  have houter : ∀ j, M.IsOuter ((M.toCombinatorialMap.faceSucc.symm)^[j] y) := by
    intro j
    induction j with
    | zero => exact hyo
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact isOuter_symm_faceSucc ih
  intro j
  induction j with
  | zero =>
    intro hj
    have := back_step K (z := M.toCombinatorialMap.faceSucc.symm y) (w := y) (by simp)
      ((outer_iff_mem K _).mp (houter 1)) hlen hy
    simpa using this
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have := back_step K (z := (M.toCombinatorialMap.faceSucc.symm)^[j + 2] y)
      (w := (M.toCombinatorialMap.faceSucc.symm)^[j + 1] y)
      (by rw [Function.iterate_succ_apply']; simp)
      ((outer_iff_mem K _).mp (houter (j + 2))) (c := (stageN ζ m).outerCycle.length - 1 - j)
      (by omega) h1
    rw [this]
    simp only [show (stageN ζ m).outerCycle.length - 1 - j ≠ 0 by omega, if_false]
    congr 1

/-- The right boundary darts: `(φ⁻¹)^(j+1) y` is the reverse of the `j`-th right boundary edge. -/
theorem run_right (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (K : KIso (stageN ζ m) M)
    (hUL : 0 < (stageN ζ m).UL.length) {y : Fin N}
    (hy : (K.e y).1 = 2 * (stageN ζ m).UL[0]) :
    ∀ j (hj : j < (stageN ζ m).LR.length),
      (K.e ((M.toCombinatorialMap.faceSucc.symm)^[j + 1] y)).1 = 2 * (stageN ζ m).LR[j] + 1 := by
  have hoc := outerCycle_cut hL hA (m := m)
  intro j hj
  have hlenoc : (stageN ζ m).outerCycle.length = (stageN ζ m).UL.length + (stageN ζ m).LR.length := by
    rw [hoc]; simp
  have hlen : 0 < (stageN ζ m).outerCycle.length := by omega
  have h0 : (stageN ζ m).outerCycle[0]'hlen = 2 * (stageN ζ m).UL[0] := by
    simp only [hoc, List.getElem_append_left, List.getElem_map, hUL, List.length_map]
  have := run_back K hlen (by rw [hy, h0]) j (by omega)
  rw [this]
  have hge : (stageN ζ m).UL.length ≤ (stageN ζ m).outerCycle.length - 1 - j := by omega
  have hq : (stageN ζ m).outerCycle.length - 1 - j <
      ((stageN ζ m).UL.map (2 * ·) ++ ((stageN ζ m).LR.reverse.map (2 * · + 1))).length := by
    rw [← hoc]; omega
  have e1 : (stageN ζ m).outerCycle[(stageN ζ m).outerCycle.length - 1 - j]'(by omega) =
      ((stageN ζ m).UL.map (2 * ·) ++ ((stageN ζ m).LR.reverse.map (2 * · + 1)))[
        (stageN ζ m).outerCycle.length - 1 - j]'hq := List.getElem_of_eq hoc _
  rw [e1, List.getElem_append_right (by simpa using hge)]
  simp only [List.getElem_map, List.getElem_reverse, List.length_map]
  have hidx : (stageN ζ m).LR.length - 1 - ((stageN ζ m).outerCycle.length - 1 - j -
      (stageN ζ m).UL.length) = j := by omega
  simp [hidx]

end BipolarBusemann.Internal.Quadrant

end
