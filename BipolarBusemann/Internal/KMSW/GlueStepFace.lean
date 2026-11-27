module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueStepEast

/-!
# The step relation for the face step (packet K4b, deliverable 4): the new-dart lists

Case (2)(a) of Definition 2.3 (`x + 1 ≤ |UL|`, so no new missing lower-left edges): the new edges have the ids
`|E|, …, |E| + y`; their darts are matched with `newF (y + 1)` and `newB (y + 1)`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

theorem newF_getElem (n i : ℕ) (hi : i < (newF n).length) :
    ((newF n)[i]'hi).1 = 2 * i := by
  simp [newF]

theorem newB_getElem (n i : ℕ) (hi : i < (newB n).length) :
    ((newB n)[i]'hi).1 = 2 * (n - 1 - i) + 1 := by
  simp [newB, List.getElem_reverse]

end QMap

namespace KState

variable {s s' : KState}

theorem g_new_fwd (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n) {i : ℕ} (hi : i < n) :
    dsplit hn (dartOf h' (2 * (s.E.length + i))) = Sum.inr ⟨2 * i, by omega⟩ := by
  rw [dsplit_dartOf_new h' hn (x := 2 * (s.E.length + i)) (by omega) (by omega)]
  exact congrArg Sum.inr (Fin.ext (by simp; omega))

theorem g_new_bwd (h' : Good s') {n : ℕ} (hn : s'.E.length = s.E.length + n) {i : ℕ} (hi : i < n) :
    dsplit hn (dartOf h' (2 * (s.E.length + i) + 1)) = Sum.inr ⟨2 * i + 1, by omega⟩ := by
  rw [dsplit_dartOf_new h' hn (x := 2 * (s.E.length + i) + 1) (by omega) (by omega)]
  exact congrArg Sum.inr (Fin.ext (by simp; omega))

theorem map_g_newF_tail (h' : Good s') {y n : ℕ} (hny : n = y + 1)
    (hn : s'.E.length = s.E.length + n) :
    (((List.range y).map (fun i => s.E.length + 0 + 1 + i)).map (fun e => 2 * e)).map
        (fun x => dsplit hn (dartOf h' x)) =
      ((QMap.newF n).drop 1).map Sum.inr := by
  subst hny
  apply List.ext_getElem
  · simp [QMap.newF_length]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h1 ⊢
    have := g_new_fwd (s := s) h' hn (i := i + 1) (by omega)
    rw [show 2 * (s.E.length + 0 + 1 + i) = 2 * (s.E.length + (i + 1)) by omega, this]
    simp only [List.getElem_drop]
    exact congrArg Sum.inr (Fin.ext (by simp only; rw [QMap.newF_getElem]; omega))

theorem map_g_newB (h' : Good s') {y n : ℕ} (hny : n = y + 1)
    (hn : s'.E.length = s.E.length + n) :
    ((((s.E.length + 0) :: (List.range y).map (fun i => s.E.length + 0 + 1 + i)).reverse).map
        (fun e => 2 * e + 1)).map (fun x => dsplit hn (dartOf h' x)) =
      (QMap.newB n).map Sum.inr := by
  subst hny
  apply List.ext_getElem
  · simp [QMap.newB_length]
  · intro i h1 h2
    simp only [List.getElem_map, List.length_map, List.length_reverse, List.length_cons,
      List.length_range] at h1 ⊢
    simp only [List.getElem_reverse, List.length_cons, List.length_map, List.length_range,
      List.getElem_cons]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with hz
    · have := g_new_bwd (s := s) h' hn (i := 0) (by omega)
      rw [show 2 * (s.E.length + 0) + 1 = 2 * (s.E.length + 0) + 1 from rfl, this]
      exact congrArg Sum.inr (Fin.ext (by simp only; rw [QMap.newB_getElem]; omega))
    · have := g_new_bwd (s := s) h' hn (i := y - i) (by omega)
      rw [show 2 * (s.E.length + 0 + 1 + (y + 1 - 1 - i - 1)) + 1 =
        2 * (s.E.length + (y - i)) + 1 by omega, this]
      exact congrArg Sum.inr (Fin.ext (by simp only; rw [QMap.newB_getElem]; omega))

theorem newF_take_one (n : ℕ) (hn : 0 < n) : (QMap.newF n).take 1 = [⟨0, by omega⟩] := by
  apply List.ext_getElem
  · simp [QMap.newF_length]; omega
  · intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this
    simp only [List.getElem_take, List.getElem_cons_zero]
    exact Fin.ext (by rw [QMap.newF_getElem])

theorem kmapQ_step_face (h : Good s) {x y : ℕ} (hx : x + 1 ≤ s.UL.length) :
    Nonempty (QMap.QIso (kmapQ (s.step (.face x y)) (h.step (.face x y)))
      (QMap.glue (kmapQ s h) (kmapQ_noMissing h) (.face x y))) := by
  have hw := h.inv.wf
  have hk : 0 < s.UL.length := by omega
  have hfm : fm s x = 0 := by simp only [fm, faceM]; omega
  have hfj : fj s x = s.UL.length - (x + 1) := by simp only [fj, faceJ]; omega
  have hlen : (s.stepFace x y).E.length = s.E.length + (y + 1) := by
    rw [face_len, hfm]; omega
  have hn : (s.step (.face x y)).E.length = s.E.length + QMap.glueN (kmapQ s h) (.face x y) := hlen
  have hn' : (s.step (.face x y)).E.length = s.E.length + (y + 1) := hlen
  have hULlen : (kmapQ s h).UL.length = s.UL.length := by simp [kmapQ_UL, fwdList]
  have hUL' : (s.step (.face x y)).UL = s.UL.take (s.UL.length - (x + 1)) ++ [s.E.length] := by
    show (s.stepFace x y).UL = _
    rw [stepFace_UL, hfj, hfm]; simp
  have hUR' : (s.step (.face x y)).UR =
      (List.range y).map (fun i => s.E.length + 0 + 1 + i) ++ s.UR := by
    show (s.stepFace x y).UR = _
    rw [stepFace_UR, hfm]
  have hLR' : (s.step (.face x y)).LR = s.LR := stepFace_LR s x y
  have hLL' : (s.step (.face x y)).LL = s.LL := by
    show (s.stepFace x y).LL = _
    rw [stepFace_LL, hfm]; simp
  refine exists_qiso h (h.step (.face x y)) (.face x y) hn ?_ ?_ ?_ ?_ ?_ ?_
  · -- missing flags
    intro d
    by_cases hd : d.1 < 2 * s.E.length
    · rw [dsplit_lt hn d hd]
      simp only [QMap.glueMiss, Sum.elim_inl]
      show ((s.step (.face x y)).E[d.1 / 2]?).map ERec.missing = some true ↔
        (s.E[d.1 / 2]?).map ERec.missing = some true
      rw [missing_iff d.2, missing_iff hd]
      show ((s.stepFace x y).edge (d.1 / 2)).missing = true ↔ _
      rw [face_old s x y (by omega)]
    · rw [dsplit_ge hn d hd]
      simp only [QMap.glueMiss, Sum.elim_inr]
      show ((s.step (.face x y)).E[d.1 / 2]?).map ERec.missing = some true ↔ 2 ≤ d.1 - 2 * s.E.length
      rw [missing_iff d.2]
      show ((s.stepFace x y).edge (d.1 / 2)).missing = true ↔ _
      have hd2 : d.1 < 2 * (s.E.length + (y + 1)) := by have := d.2; omega
      by_cases h0 : d.1 / 2 = s.E.length
      · have := face_lam s x y
        rw [hfm, Nat.add_zero] at this
        rw [h0, this]
        simp [faceLam]
        omega
      · have hi : d.1 / 2 - s.E.length - 1 < y := by omega
        have := face_mR s x y hi
        rw [hfm, show s.E.length + 0 + 1 + (d.1 / 2 - s.E.length - 1) = d.1 / 2 by omega] at this
        rw [this]
        simp
        omega
  · -- UL
    have g0 : dsplit hn (dartOf (h.step (.face x y)) (2 * s.E.length)) = Sum.inr ⟨0, by omega⟩ := by
      have := g_new_fwd (s := s) (h.step (.face x y)) hn (i := 0) (by omega)
      simpa using this
    rw [kmapQ_UL, hUL', fwdList_map_dsplit (h.step (.face x y)) hn, List.map_append,
      List.map_append,
      map_g_fwd h (h.step (.face x y)) hn (l := s.UL.take (s.UL.length - (x + 1)))
        (fun f hf => hw.lt f (by
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_take hf)))))]
    simp only [QMap.glueUL, newF_take_one _ (show 0 < QMap.glueN (kmapQ s h) (.face x y) by
      simp [QMap.glueN]), List.map_cons, List.map_nil, List.map_take, kmapQ_UL, fwdList, g0, List.length_map]
  · -- UR
    rw [kmapQ_UR, hUR', fwdList_map_dsplit (h.step (.face x y)) hn, List.map_append,
      List.map_append, map_g_newF_tail (n := QMap.glueN (kmapQ s h) (.face x y)) (h.step (.face x y)) rfl hn,
      map_g_fwd h (h.step (.face x y)) hn (l := s.UR) (fun f hf => hw.lt f (by simp [hf]))]
    simp [QMap.glueUR, kmapQ_UR, fwdList]
  · -- LR
    rw [kmapQ_LR, hLR', fwdList_map_dsplit (h.step (.face x y)) hn,
      map_g_fwd h (h.step (.face x y)) hn (l := s.LR) (fun f hf => hw.lt f (by simp [hf]))]
    simp [QMap.glueLR]
  · -- LL
    rw [kmapQ_LL, hLL', fwdList_map_dsplit (h.step (.face x y)) hn,
      map_g_fwd h (h.step (.face x y)) hn (l := s.LL) (fun f hf => hw.lt f (by simp [hf]))]
    simp [QMap.glueLL]
  · -- cycles
    intro l hl
    have hcyc := cycles_stepFace s x y
    simp only [hfm, hfj, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero] at hcyc
    have hcyc' : (s.step (.face x y)).cycles = _ := hcyc
    rw [hcyc'] at hl
    have hglue := kmapQ_glueHyp h
    have h' := h.step (.face x y)
    have hnN : 0 < QMap.glueN (kmapQ s h) (.face x y) := by simp [QMap.glueN]
    have hF : (QMap.newF (QMap.glueN (kmapQ s h) (.face x y))).map
        (Sum.inr : Fin (2 * QMap.glueN (kmapQ s h) (.face x y)) →
          Fin (2 * s.E.length) ⊕ Fin (2 * QMap.glueN (kmapQ s h) (.face x y))) =
        [Sum.inr ⟨0, by omega⟩] ++
          ((QMap.newF (QMap.glueN (kmapQ s h) (.face x y))).drop 1).map Sum.inr := by
      conv_lhs => rw [← List.take_append_drop 1 (QMap.newF (QMap.glueN (kmapQ s h) (.face x y)))]
      rw [List.map_append, newF_take_one _ hnN]
      rfl
    have g0 : dsplit hn (dartOf h' (2 * s.E.length)) = Sum.inr ⟨0, by omega⟩ := by
      have := g_new_fwd (s := s) h' hn (i := 0) (by omega)
      simpa using this
    rcases List.mem_cons.mp hl with rfl | hl'
    · -- the external cycle
      have hlist : (((s.UL.take (s.UL.length - (x + 1)) ++ [s.E.length]).map (2 * ·) ++
          ((List.range y).map (fun i => s.E.length + 0 + 1 + i) ++ s.UR).map (2 * ·) ++
          s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1))).map
            (fun x => dsplit hn (dartOf h' x)) =
          ((kmapQ s h).UL.take ((kmapQ s h).UL.length - (x + 1))).map Sum.inl ++
            (QMap.newF (QMap.glueN (kmapQ s h) (.face x y))).map Sum.inr ++
            ((kmapQ s h).UR ++ (kmapQ s h).LR.reverse.map (kmapQ s h).B.toCombinatorialMap.edgeInv ++
              (kmapQ s h).LL.reverse.map (kmapQ s h).B.toCombinatorialMap.edgeInv).map Sum.inl := by
        simp only [List.map_append]
        rw [map_g_fwd h h' hn (l := s.UL.take (s.UL.length - (x + 1)))
            (fun f hf => hw.lt f (by
              simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_take hf))))),
          map_g_newF_tail (n := QMap.glueN (kmapQ s h) (.face x y)) h' rfl hn,
          map_g_fwd h h' hn (l := s.UR) (fun f hf => hw.lt f (by simp [hf])),
          map_g_bwd h h' hn (l := s.LR.reverse) (fun f hf => hw.lt f (by simp at hf; simp [hf])),
          map_g_bwd h h' hn (l := s.LL.reverse) (fun f hf => hw.lt f (by simp at hf; simp [hf])),
          hF]
        simp [fwdList, List.map_reverse, List.map_take, g0]
      rw [hlist]
      exact (QMap.glue_face_cycChains (M := kmapQ s h) hglue (x := x) (y := y) (by
        rw [hULlen]; exact hx)).1
    · rcases List.mem_append.mp hl' with hl'' | hl''
      · have hl2 : l ∈ s.cycles := List.mem_cons_of_mem _ hl''
        have hmap : l.map (fun x => dsplit hn (dartOf h' x)) = (l.map (dartOf h)).map Sum.inl := by
          rw [List.map_map]
          apply List.map_congr_left
          intro z hz
          exact dsplit_dartOf_old h h' hn (CycPart.lt_of_cyc h.perm hl2 hz)
        rw [hmap]
        exact QMap.glue_other_cycChain hglue (t := .face x y) (by
          show x + 1 ≤ (kmapQ s h).UL.length
          rw [hULlen]; exact hx) (cycChain_faceSucc h hl2) (face_not_outerList h hl'')
      · simp only [List.mem_singleton] at hl''
        subst hl''
        have hlist : (faceCycle (List.drop (s.UL.length - (x + 1)) s.UL,
            s.E.length :: List.map (fun i => s.E.length + 1 + i) (List.range y))).map
              (fun x => dsplit hn (dartOf h' x)) =
            ((kmapQ s h).UL.drop ((kmapQ s h).UL.length - (x + 1))).map Sum.inl ++
              (QMap.newB (QMap.glueN (kmapQ s h) (.face x y))).map Sum.inr := by
          unfold faceCycle
          simp only [List.map_append]
          rw [map_g_fwd h h' hn (l := s.UL.drop (s.UL.length - (x + 1)))
            (fun f hf => hw.lt f (by
              simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop hf))))),
            ← map_g_newB (n := QMap.glueN (kmapQ s h) (.face x y)) h' rfl hn]
          simp [fwdList, List.map_drop]
        rw [hlist]
        exact (QMap.glue_face_cycChains (M := kmapQ s h) hglue (x := x) (y := y) (by
          rw [hULlen]; exact hx)).2

end KState

end BipolarBusemann

end
