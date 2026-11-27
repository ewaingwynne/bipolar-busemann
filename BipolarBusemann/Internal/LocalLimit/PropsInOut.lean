module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.Glue
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Internal.Infinite.LocalInt
public import BipolarBusemann.Internal.Infinite.StageSel
public import BipolarBusemann.Internal.KMSW.QIsQMain
public import BipolarBusemann.Internal.KMSW.QExtraFace
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.LocalLimit.BallExhaust

/-!
# No sink and no source in the whole-plane map (packet LL-Q1, part 2)

Every vertex of the whole-plane map is, in some stage, off the outer cycle (`VertexExh`).  An interior vertex of
a stage is neither the source nor the sink of the completed `Q`-map (both are on the outer face), so it has an
incoming and an outgoing present edge there; present edges are `λ_i`'s.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.PropsInOut

open KState

theorem qExtra_stageN (ζ : ℕ → Step) (k : ℕ) : QExtra (stageN ζ k) := by
  rw [stageN_eq_runSteps]; exact qExtra_runSteps _

theorem exists_in (ζ : ℕ → Step) {k t : ℕ} (ht : t ≤ k) (σ : Bool)
    (hv : IntV (stageN ζ k) (endId ζ t σ)) : ∃ i ≤ k, endId ζ i true = endId ζ t σ := by
  set s := stageN ζ k with hs
  have h : Good s := good_stageN ζ k
  have hQ := isQ_kmapQ h (qExtra_stageN ζ k)
  obtain ⟨z, hz, hzv⟩ := endId_dart ζ ht σ
  by_contra hno
  push Not at hno
  have hall : ∀ e < s.E.length, (s.edge e).head ≠ s.vt z := by
    intro e he hhe
    have hd : s.vt (2 * e + 1) = endId ζ t σ := by
      rw [← hzv, ← hhe]; unfold vt; simp
      rw [show (2 * e + 1) / 2 = e by omega]
    have hlt : 2 * e + 1 < 2 * s.E.length := by omega
    have hpres := IntV.present h hv hd hlt
    have h2 : (2 * e + 1) / 2 = e := by omega
    rw [h2] at hpres
    obtain ⟨i, hi, hie⟩ := present_is_lam ζ k e he hpres
    apply hno i hi
    rw [endId_eq_edge_ends ζ hi true, hie]
    simp only [ite_true]
    rw [← hzv, ← hhe]
  have hS := (isSrc_iff h ⟨z, hz⟩).2 hall
  obtain ⟨u, -, hu, hhd⟩ := hQ.source
  have hzu := hu _ hS
  obtain ⟨d0, hd0⟩ : ∃ d0, (kmapQ s h).UL.head? = some d0 := by
    have := hQ.ul_ne
    cases hh : (kmapQ s h).UL with
    | nil => exact absurd hh this
    | cons a l => exact ⟨a, rfl⟩
  have hd0u := hhd d0 hd0
  have hmem : d0 ∈ (kmapQ s h).UL := List.mem_of_mem_head? hd0
  have hout : d0.1 ∈ s.outerCycle := by
    rw [← outerList_val h]
    refine List.mem_map_of_mem ?_
    simp only [QMap.outerList, List.mem_append]
    exact Or.inl (Or.inl (Or.inl hmem))
  have heq : s.vt d0.1 = s.vt z := by
    rw [← mk_eq_iff h (x := d0) (y := ⟨z, hz⟩)]
    exact hd0u.trans hzu.symm
  exact IntV.not_outer hv (heq.trans hzv) hout

theorem exists_out (ζ : ℕ → Step) {k t : ℕ} (ht : t ≤ k) (σ : Bool)
    (hv : IntV (stageN ζ k) (endId ζ t σ)) : ∃ i ≤ k, endId ζ i false = endId ζ t σ := by
  set s := stageN ζ k with hs
  have h : Good s := good_stageN ζ k
  have hQ := isQ_kmapQ h (qExtra_stageN ζ k)
  obtain ⟨z, hz, hzv⟩ := endId_dart ζ ht σ
  by_contra hno
  push Not at hno
  have hall : ∀ e < s.E.length, (s.edge e).tail ≠ s.vt z := by
    intro e he hhe
    have hd : s.vt (2 * e) = endId ζ t σ := by
      rw [← hzv, ← hhe]; unfold vt; simp
    have hlt : 2 * e < 2 * s.E.length := by omega
    have hpres := IntV.present h hv hd hlt
    have h2 : (2 * e) / 2 = e := by omega
    rw [h2] at hpres
    obtain ⟨i, hi, hie⟩ := present_is_lam ζ k e he hpres
    apply hno i hi
    rw [endId_eq_edge_ends ζ hi false, hie]
    simp only [Bool.false_eq_true, ite_false]
    rw [← hzv, ← hhe]
  have hS := (isSnk_iff h ⟨z, hz⟩).2 hall
  obtain ⟨t', -, ht', hhd⟩ := hQ.sink
  have hzt := ht' _ hS
  obtain ⟨d1, hd1⟩ : ∃ d1, ((kmapQ s h).UL ++ (kmapQ s h).UR).getLast? = some d1 := by
    have := hQ.ul_ne
    cases hh : ((kmapQ s h).UL ++ (kmapQ s h).UR).getLast? with
    | none =>
      exfalso
      rw [List.getLast?_eq_none_iff] at hh
      exact this (List.append_eq_nil_iff.mp hh).1
    | some a => exact ⟨a, rfl⟩
  have hd1t := hhd d1 hd1
  have hmem : d1 ∈ (kmapQ s h).UL ++ (kmapQ s h).UR := List.mem_of_getLast? hd1
  have hout : d1.1 ∈ s.outerCycle := by
    rw [← outerList_val h]
    refine List.mem_map_of_mem ?_
    simp only [QMap.outerList, List.mem_append] at hmem ⊢
    rcases hmem with h1 | h1
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h1))
  have heq : s.vt ((kmapQ s h).B.toCombinatorialMap.edgeInv d1).1 = s.vt z := by
    rw [← mk_eq_iff h (x := (kmapQ s h).B.toCombinatorialMap.edgeInv d1) (y := ⟨z, hz⟩)]
    exact hd1t.trans hzt.symm
  have hv' := IntV.xor1_not_outer h hv (heq.trans hzv)
  rw [kmapQ_edgeInv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hv'
  exact hv' hout

theorem vtx_in_out (ξ : ℤ → Step) (hV : Ball.VertexExh ξ) (v : Vtx ξ) :
    (∃ w : Vtx ξ, Nonempty (w ⟶ v)) ∧ (∃ w : Vtx ξ, Nonempty (v ⟶ w)) := by
  obtain ⟨q, rfl⟩ := Quot.exists_rep v
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV q.1 q.2
  have ht : (q.1 - a₀).toNat ≤ k₀ := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi, hie⟩ := exists_in (shiftSeq ξ a₀) ht q.2 hint
    have hglue : Quot.mk (Glue ξ) (a₀ + i, true) = (Quot.mk (Glue ξ) q : Vtx ξ) := by
      refine Quot.sound ⟨a₀, by simp; omega, ?_⟩
      have : (a₀ + (i : ℤ) - a₀).toNat = i := by omega
      rw [this]; exact hie
    exact ⟨Quot.mk (Glue ξ) (a₀ + i, false), ⟨⟨a₀ + i, rfl, hglue⟩⟩⟩
  · obtain ⟨i, hi, hie⟩ := exists_out (shiftSeq ξ a₀) ht q.2 hint
    have hglue : Quot.mk (Glue ξ) (a₀ + i, false) = (Quot.mk (Glue ξ) q : Vtx ξ) := by
      refine Quot.sound ⟨a₀, by simp; omega, ?_⟩
      have : (a₀ + (i : ℤ) - a₀).toNat = i := by omega
      rw [this]; exact hie
    exact ⟨Quot.mk (Glue ξ) (a₀ + i, true), ⟨⟨a₀ + i, hglue, rfl⟩⟩⟩

end Internal.LocalLimit.PropsInOut

end BipolarBusemann

end
