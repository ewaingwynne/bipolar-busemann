/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutProp
public import BipolarBusemann.Internal.Quadrant.Prop37Cut
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Internal.Quadrant.StructureCutStage
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.Infinite.EmbFaceR

/-!
# Prop 3.7, shift-bead lemma, step 1: stage regeneration at a cut (packet G5c)

Let `n = m + 1` be a cut time of a quadrant walk `ζ` (`A_n ∩ B_n`) and `ψ = θ_n ζ`.  The stage
`stageN ζ (n + j)` is the stage `stageN ζ m` followed by a copy of the stage `stageN ψ j`, with
edge `e` of the copy having id `|E_m| + e`, vertex `0` of the copy being the cut vertex `c = λ̂_n^-` and
vertex `v ≥ 1` of the copy having id `nv_m + v - 1` (`ShiftRel`, `shiftRel_stageN`).  The step
`ζ (n + j) = ψ j` acts only on the copy because `B_n` makes `L̂(ψ) ≥ 0`, i.e. a face step of `ψ`
consumes only edges of the copy.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.KState

/-- The vertex map of the shifted copy: `0 ↦ c`, `v ↦ nv0 + v - 1` for `v ≥ 1`. -/
def shV (nv0 c v : ℕ) : ℕ := if v = 0 then c else nv0 + v - 1

/-- The edge record of the copy, transported to the big stage. -/
def shRec (nv0 c : ℕ) (r : ERec) : ERec := ⟨shV nv0 c r.tail, shV nv0 c r.head, r.missing⟩

/-- `S` is the base stage `(E0, UL0, nv0)` followed by a copy of `s`. -/
structure ShiftRel (E0 : List ERec) (UL0 : List ℕ) (nv0 c : ℕ) (s S : KState) : Prop where
  E : S.E = E0 ++ s.E.map (shRec nv0 c)
  nv : S.nv + 1 = nv0 + s.nv
  UL : S.UL = UL0 ++ s.UL.map (E0.length + ·)
  UR : S.UR = s.UR.map (E0.length + ·)

variable {E0 : List ERec} {UL0 : List ℕ} {nv0 c : ℕ} {s S : KState}

theorem ShiftRel.length (h : ShiftRel E0 UL0 nv0 c s S) : S.E.length = E0.length + s.E.length := by
  rw [h.E]; simp

theorem ShiftRel.edge (h : ShiftRel E0 UL0 nv0 c s S) {e : ℕ} (he : e < s.E.length) :
    S.edge (E0.length + e) = shRec nv0 c (s.edge e) := by
  rw [edge_of_lt s he, edge_def, h.E, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem he]
  rfl

theorem ShiftRel.ULlength (h : ShiftRel E0 UL0 nv0 c s S) : S.UL.length = UL0.length + s.UL.length := by
  rw [h.UL]; simp

theorem ShiftRel.getD_UL (h : ShiftRel E0 UL0 nv0 c s S) {i : ℕ} (hi : i < s.UL.length) :
    S.UL.getD (UL0.length + i) 0 = E0.length + s.UL.getD i 0 := by
  rw [h.UL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

theorem ShiftRel.active (h : ShiftRel E0 UL0 nv0 c s S) (hne : s.UL ≠ []) :
    S.active = E0.length + s.active := by
  unfold KState.active
  rw [h.UL, List.getLast?_append, List.getLast?_map]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (show s.UL.getLast? ≠ none by
    rw [Ne, List.getLast?_eq_none_iff]; exact hne)
  simp [ha]

theorem shV_new (hnv : S.nv + 1 = nv0 + s.nv) (hs : 1 ≤ s.nv) (i : ℕ) :
    shV nv0 c (s.nv + i) = S.nv + i := by
  unfold shV; simp only [show s.nv + i ≠ 0 by omega, ↓reduceIte]; omega

theorem shV_new' {nv0 c nv nv' : ℕ} (hnv : nv' + 1 = nv0 + nv) (hs : 1 ≤ nv) (i : ℕ) :
    shV nv0 c (nv + i) = nv' + i := by
  unfold shV; simp only [show nv + i ≠ 0 by omega, ↓reduceIte]; omega

theorem ShiftRel.ft (h : ShiftRel E0 UL0 nv0 c s S) (hw : WfP s) :
    KState.ft S = shV nv0 c (KState.ft s) := by
  have hl : s.active < s.E.length := hw.lt _ (by simp [hw.active_mem])
  unfold KState.ft
  rw [h.active hw.ne, h.edge hl]; rfl

theorem ShiftRel.fu (h : ShiftRel E0 UL0 nv0 c s S) (hw : WfP s) (x : ℕ) (hx : x + 1 ≤ s.UL.length) :
    KState.fu S x = shV nv0 c (KState.fu s x) := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hfj : fj S x = UL0.length + fj s x := by
    unfold fj faceJ; rw [h.ULlength]; omega
  have hj : fj s x < s.UL.length := by unfold fj faceJ; omega
  rw [fu_eq_getD, fu_eq_getD, hfj, h.getD_UL hj]
  have hlt : s.UL.getD (fj s x) 0 < s.E.length := hw.lt _ (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (getD_mem_of_lt hj))))
  rw [h.edge hlt]; rfl

theorem ShiftRel.stepEast (h : ShiftRel E0 UL0 nv0 c s S) (hs : Inv s) :
    ShiftRel E0 UL0 nv0 c s.stepEast S.stepEast := by
  have hw := hs.wf
  have hl : s.active < s.E.length := hw.lt _ (by simp [hw.active_mem])
  cases hUR : s.UR with
  | nil =>
    have hUR' : S.UR = [] := by rw [h.UR, hUR]; rfl
    obtain ⟨e1, e2, e3, -, -, e6, -⟩ := stepEast_nil_fields s hUR
    obtain ⟨f1, f2, f3, -, -, f6, -⟩ := stepEast_nil_fields S hUR'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f1, e1, h.E]
      have hh : (S.edge S.active).head = shV nv0 c (s.edge s.active).head := by
        rw [h.active hw.ne, h.edge hl]; rfl
      have hnv : S.nv = shV nv0 c s.nv := by
        have := hs.nv2
        have := shV_new' (c := c) h.nv (by omega) 0
        simpa using this.symm
      simp only [List.map_append, List.map_cons, List.map_nil, shRec, hh, hnv, List.append_assoc]
    · rw [f6, e6]; have := h.nv; omega
    · rw [f2, e2, h.UL, h.length]; simp
    · rw [f3, e3]; rfl
  | cons e UR' =>
    have hUR' : S.UR = (E0.length + e) :: UR'.map (E0.length + ·) := by rw [h.UR, hUR]; rfl
    obtain ⟨e1, e2, e3, -, -, e6, -⟩ := stepEast_cons_fields s e UR' hUR
    obtain ⟨f1, f2, f3, -, -, f6, -⟩ := stepEast_cons_fields S _ _ hUR'
    have he : e < s.E.length := hw.lt e (by simp [hUR])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f1, e1, h.E, h.edge he, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
        List.map_set]
      rfl
    · rw [f6, e6]; exact h.nv
    · rw [f2, e2, h.UL]; simp
    · rw [f3, e3]

theorem shRec_faceLam {nv nv' : ℕ} (hnv : nv' + 1 = nv0 + nv) (hs : 1 ≤ nv) (y u t : ℕ) :
    shRec nv0 c (faceLam nv 0 y u t) = faceLam nv' 0 y (shV nv0 c u) (shV nv0 c t) := by
  unfold shRec faceLam
  have h0 := shV_new' (c := c) hnv hs 0
  simp only [Nat.add_zero, lt_irrefl, ↓reduceIte] at h0 ⊢
  by_cases hy : 0 < y
  · simp [hy, h0]
  · simp [hy]

theorem map_shRec_faceMR {nv nv' : ℕ} (hnv : nv' + 1 = nv0 + nv) (hs : 1 ≤ nv) (y t : ℕ) :
    (faceMR nv y t).map (shRec nv0 c) = faceMR nv' y (shV nv0 c t) := by
  unfold faceMR
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have h1 := shV_new' (c := c) hnv hs i
  have h2 := shV_new' (c := c) hnv hs (i + 1)
  have h2' : shV nv0 c (nv + (i + 1)) = nv' + (i + 1) := by rw [← add_assoc]; exact h2
  simp only [Function.comp, shRec, h1]
  by_cases hi : i + 1 < y
  · simp [hi, h2', add_assoc]
  · simp [hi]

theorem ShiftRel.stepFace (h : ShiftRel E0 UL0 nv0 c s S) (hs : Inv s) (x y : ℕ)
    (hx : x + 1 ≤ s.UL.length) : ShiftRel E0 UL0 nv0 c (s.stepFace x y) (S.stepFace x y) := by
  have hw := hs.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hfm : fm s x = 0 := by unfold fm faceM; omega
  have hfmS : fm S x = 0 := by unfold fm faceM; rw [h.ULlength]; omega
  have hfj : fj S x = UL0.length + fj s x := by
    unfold fj faceJ; rw [h.ULlength]; omega
  have hj : fj s x < s.UL.length := by unfold fj faceJ; omega
  have hft := h.ft hw
  have hfu := h.fu hw x hx
  have hnv2 := hs.nv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepFace_E, stepFace_E, h.E, hfm, hfmS]
    simp only [faceNR, List.range_zero, List.map_nil, List.append_nil, List.map_append,
      List.append_assoc, List.map_cons, Nat.add_zero]
    rw [shRec_faceLam (c := c) h.nv (by omega), map_shRec_faceMR (c := c) h.nv (by omega), hft, hfu]
  · rw [stepFace_nv, stepFace_nv, hfm, hfmS]; have := h.nv; omega
  · rw [stepFace_UL, stepFace_UL, hfm, hfmS, hfj, h.UL, h.length]
    simp only [List.take_append, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, Nat.add_zero]
    rw [List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.map_take]
  · rw [stepFace_UR, stepFace_UR, hfm, hfmS, h.UR, h.length]
    simp only [List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    omega


open BipolarBusemann.Infrastructure.Walk in
/-- **Stage regeneration at a cut.**  For an `A_{m+1} ∩ B_{m+1}` time, the stage `m + 1 + j` of `ζ` is
the stage `m` followed by a copy of the stage `j` of `θ_{m+1} ζ`. -/
theorem shiftRel_stageN {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) (j : ℕ) :
    ShiftRel (stageN ζ m).E (stageN ζ m).UL (stageN ζ m).nv (endId ζ (m + 1) false)
      (stageN (shiftN (m + 1) ζ) j) (stageN ζ (m + 1 + j)) := by
  have hLψ : ∀ i, 0 ≤ (ZwalkN (shiftN (m + 1) ζ) i).1 := (quadB_iff_shift ζ (m + 1)).1 hB
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  induction j with
  | zero =>
    have hs := stageN_succ_eq_stepEast hz
    obtain ⟨e1, e2, e3, -, -, e6, -⟩ := stepEast_nil_fields (stageN ζ m) hUR
    have hc := endId_succ_east_nil hUR hz
    show ShiftRel _ _ _ _ KState.init (stageN ζ (m + 1))
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]
      simp only [KState.init, List.map_cons, List.map_nil, shRec, shV, hc]
      simp
    · rw [e6]; simp [KState.init]
    · rw [e2]; simp [KState.init]
    · rw [e3]; simp [KState.init]
  | succ j ih =>
    have e : stageN ζ (m + 1 + (j + 1)) = (stageN ζ (m + 1 + j)).step (ζ (m + 1 + j)) := rfl
    have e' : stageN (shiftN (m + 1) ζ) (j + 1) =
        (stageN (shiftN (m + 1) ζ) j).step (shiftN (m + 1) ζ j) := rfl
    have hstep : ζ (m + 1 + j) = shiftN (m + 1) ζ j := rfl
    rw [e, e', hstep]
    cases hsj : shiftN (m + 1) ζ j with
    | east => exact ih.stepEast (inv_stageN _ j)
    | face x y =>
      refine ih.stepFace (inv_stageN _ j) x y ?_
      have h1 := UL_length_stageN hLψ j
      have h2 := hLψ (j + 1)
      rw [ZwalkN_succ, hsj] at h2
      simp only [Step.vec, Prod.fst_add] at h2
      omega

end BipolarBusemann.Internal.Quadrant
