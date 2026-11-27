module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GlueStepBase

/-!
# The step relation for the east step (packet K4b, deliverable 4)

`kmapQ (s.step east) ≅ glue (kmapQ s) east`, in the two cases (1)(a) (`UR ≠ []`, an existing missing edge
becomes present) and (1)(b) (`UR = []`, a new pendant edge).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

theorem fwdList_map_dsplit {s' : KState} (h' : Good s') {n a : ℕ} (hn : s'.E.length = a + n)
    (l : List ℕ) :
    (fwdList h' l).map (dsplit hn) =
      (l.map (fun e => 2 * e)).map (fun x => dsplit hn (dartOf h' x)) := by
  unfold fwdList
  simp only [List.map_map]
  rfl

theorem newF_zero {n : ℕ} (hn : n = 0) : QMap.newF n = [] := by subst hn; rfl

theorem newF_one {n : ℕ} (hn : n = 1) : QMap.newF n = [⟨0, by omega⟩] := by subst hn; rfl

theorem newB_one {n : ℕ} (hn : n = 1) : QMap.newB n = [⟨1, by omega⟩] := by subst hn; rfl

theorem kmapQ_step_east_a (h : Good s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    Nonempty (QMap.QIso (kmapQ (s.step .east) (h.step .east))
      (QMap.glue (kmapQ s h) (kmapQ_noMissing h) .east)) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  have hw := h.inv.wf
  have helt : e < s.E.length := hw.lt e (by simp [hUR])
  have hMUR : (kmapQ s h).UR = dartOf h (2 * e) :: fwdList h UR' := by simp [kmapQ_UR, fwdList, hUR]
  have hURne : (kmapQ s h).UR ≠ [] := by rw [hMUR]; simp
  have hN0 : QMap.glueN (kmapQ s h) .east = 0 := QMap.glueN_east_a hURne
  have hlen : s.stepEast.E.length = s.E.length := by rw [hE]; simp
  have hn : (s.step .east).E.length = s.E.length + QMap.glueN (kmapQ s h) .east := by
    rw [hN0]; exact hlen
  have hlt : ∀ l : List ℕ, (∀ f ∈ l, f ∈ s.UL ++ s.UR ++ s.LR ++ s.LL) → ∀ f ∈ l, f < s.E.length :=
    fun l hl f hf => hw.lt f (hl f hf)
  refine exists_qiso h (h.step .east) .east hn ?_ ?_ ?_ ?_ ?_ ?_
  · -- missing flags
    intro d
    have hd : d.1 < 2 * s.E.length := by
      have := d.2
      have h2 : (s.step .east).E.length = s.E.length := hlen
      omega
    rw [dsplit_lt hn d hd]
    simp only [QMap.glueMiss, Sum.elim_inl, hMUR, List.head?_cons, Option.map_some]
    have hN : (kmapQ (s.step .east) (h.step .east)).miss d ↔
        ¬ (e = d.1 / 2) ∧ (s.edge (d.1 / 2)).missing = true := by
      show ((s.step .east).E[d.1 / 2]?).map ERec.missing = some true ↔ _
      rw [missing_iff d.2, edge_of_E_eq s (s.step .east) hE (d.1 / 2)]
      by_cases hed : e = d.1 / 2
      · have hlt' : d.1 / 2 < s.E.length := by omega
        simp [hed, hlt']
      · simp [hed]
    have hM : (kmapQ s h).miss ⟨d.1, hd⟩ ↔ (s.edge (d.1 / 2)).missing = true :=
      missing_iff hd
    rw [hN, hM]
    have e1 : dartOf h (2 * e) = ⟨d.1, hd⟩ ↔ 2 * e = d.1 := by
      constructor
      · intro h0; have := congrArg Fin.val h0; rwa [dartOf_val h (by omega)] at this
      · intro h0; apply Fin.ext; rw [dartOf_val h (by omega)]; exact h0
    have e2 : (kmapQ s h).B.toCombinatorialMap.edgeInv (dartOf h (2 * e)) = ⟨d.1, hd⟩ ↔
        2 * e + 1 = d.1 := by
      rw [edgeInv_dartOf_fwd h helt]
      constructor
      · intro h0; have := congrArg Fin.val h0; rwa [dartOf_val h (by omega)] at this
      · intro h0; apply Fin.ext; rw [dartOf_val h (by omega)]; exact h0
    simp only [Option.some.injEq, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  · -- UL
    have hUL' : (s.step .east).UL = s.UL ++ [e] := hUL
    rw [kmapQ_UL, hUL', fwdList_map_dsplit (h.step .east) hn, map_g_fwd h (h.step .east) hn
      (l := s.UL ++ [e]) (by
        intro f hf
        rcases List.mem_append.mp hf with h1 | h1
        · exact hw.lt f (by simp [h1])
        · simp only [List.mem_singleton] at h1; omega)]
    simp only [QMap.glueUL, newF_zero hN0, hMUR, kmapQ_UL, fwdList, List.map_append]
    simp
  · -- UR
    have hUR'' : (s.step .east).UR = UR' := hUR'
    rw [kmapQ_UR, hUR'', fwdList_map_dsplit (h.step .east) hn, map_g_fwd h (h.step .east) hn
      (l := UR') (by intro f hf; exact hw.lt f (by simp [hUR, hf]))]
    simp only [QMap.glueUR]
    rw [hMUR]
    simp
  · -- LR
    have hLR' : (s.step .east).LR = s.LR := hLR
    rw [kmapQ_LR, hLR', fwdList_map_dsplit (h.step .east) hn, map_g_fwd h (h.step .east) hn
      (l := s.LR) (by intro f hf; exact hw.lt f (by simp [hf]))]
    simp [QMap.glueLR, newF_zero hN0]
  · -- LL
    have hLL' : (s.step .east).LL = s.LL := hLL
    rw [kmapQ_LL, hLL', fwdList_map_dsplit (h.step .east) hn, map_g_fwd h (h.step .east) hn
      (l := s.LL) (by intro f hf; exact hw.lt f (by simp [hf]))]
    simp [QMap.glueLL]
  · -- cycles
    intro l hl
    have hcyc : (s.step .east).cycles = s.cycles := cycles_stepEast_cons s hUR
    rw [hcyc] at hl
    have hmap : l.map (fun x => dsplit hn (dartOf (h.step .east) x)) =
        (l.map (dartOf h)).map Sum.inl := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact dsplit_dartOf_old h (h.step .east) hn (CycPart.lt_of_cyc h.perm hl hx)
    rw [hmap]
    exact QMap.glue_east_a_cycChain hURne (cycChain_faceSucc h hl)

theorem kmapQ_step_east_b (h : Good s) (hUR : s.UR = []) :
    Nonempty (QMap.QIso (kmapQ (s.step .east) (h.step .east))
      (QMap.glue (kmapQ s h) (kmapQ_noMissing h) .east)) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  have hw := h.inv.wf
  have hMUR : (kmapQ s h).UR = [] := by simp [kmapQ_UR, fwdList, hUR]
  have hN1 : QMap.glueN (kmapQ s h) .east = 1 := QMap.glueN_east_b hMUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
  have hn : (s.step .east).E.length = s.E.length + QMap.glueN (kmapQ s h) .east := by
    rw [hN1]; exact hlen
  have h2 : (s.step .east).E.length = s.E.length + 1 := hlen
  refine exists_qiso h (h.step .east) .east hn ?_ ?_ ?_ ?_ ?_ ?_
  · -- missing flags
    intro d
    by_cases hd : d.1 < 2 * s.E.length
    · rw [dsplit_lt hn d hd]
      simp only [QMap.glueMiss, Sum.elim_inl, hMUR, List.head?_nil, Option.map_none, reduceCtorEq,
        or_self, not_false_eq_true, and_true]
      show ((s.step .east).E[d.1 / 2]?).map ERec.missing = some true ↔
        (s.E[d.1 / 2]?).map ERec.missing = some true
      have hk : ∀ k : ℕ, (s.step .east).E[k]? = (s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩])[k]? :=
        fun k => by rw [show (s.step .east).E = _ from hE]
      rw [hk, List.getElem?_append_left (by omega)]
    · rw [dsplit_ge hn d hd]
      simp only [QMap.glueMiss, Sum.elim_inr, iff_false]
      show ¬ (((s.step .east).E[d.1 / 2]?).map ERec.missing = some true)
      have hk : ∀ k : ℕ, (s.step .east).E[k]? = (s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩])[k]? :=
        fun k => by rw [show (s.step .east).E = _ from hE]
      have hd2 : d.1 / 2 = s.E.length := by have := d.2; omega
      rw [hk, hd2, List.getElem?_append_right (by omega)]
      simp
  · -- UL
    have hUL' : (s.step .east).UL = s.UL ++ [s.E.length] := hUL
    rw [kmapQ_UL, hUL', fwdList_map_dsplit (h.step .east) hn, List.map_append, List.map_append,
      map_g_fwd h (h.step .east) hn (l := s.UL) (fun f hf => hw.lt f (by simp [hf]))]
    simp only [QMap.glueUL, newF_one hN1, hMUR, kmapQ_UL, List.take_nil, List.map_nil,
      List.nil_append, List.take_succ_cons, List.map_cons]
    congr 1
    simp only [List.cons.injEq, and_true]
    rw [dsplit_dartOf_new (h.step .east) hn (x := 2 * s.E.length) le_rfl (by omega)]
    exact congrArg Sum.inr (Fin.ext (by simp))
  · -- UR
    have hUR'' : (s.step .east).UR = [] := hUR'
    rw [kmapQ_UR, hUR'']
    simp only [QMap.glueUR]
    rw [hMUR]
    simp [fwdList]
  · -- LR
    have hLR' : (s.step .east).LR = s.LR ++ [s.E.length] := hLR
    rw [kmapQ_LR, hLR', fwdList_map_dsplit (h.step .east) hn, List.map_append, List.map_append,
      map_g_fwd h (h.step .east) hn (l := s.LR) (fun f hf => hw.lt f (by simp [hf]))]
    simp only [QMap.glueLR, newF_one hN1, kmapQ_LR, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil]
    congr 1
    simp only [List.cons.injEq, and_true]
    rw [dsplit_dartOf_new (h.step .east) hn (x := 2 * s.E.length) le_rfl (by omega)]
    exact congrArg Sum.inr (Fin.ext (by simp))
  · -- LL
    have hLL' : (s.step .east).LL = s.LL := hLL
    rw [kmapQ_LL, hLL', fwdList_map_dsplit (h.step .east) hn, map_g_fwd h (h.step .east) hn
      (l := s.LL) (by intro f hf; exact hw.lt f (by simp [hf]))]
    simp [QMap.glueLL]
  · -- cycles
    intro l hl
    have hcyc := cycles_stepEast_nil s hUR
    have hcyc' : (s.step .east).cycles =
        (s.UL.map (2 * ·) ++ [2 * s.E.length, 2 * s.E.length + 1] ++
          s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) :: s.faces.map faceCycle :=
      hcyc
    rw [hcyc'] at hl
    have hglue := kmapQ_glueHyp h
    rcases List.mem_cons.mp hl with rfl | hl'
    · -- the external cycle
      have g0 := dsplit_dartOf_new (h.step .east) hn (x := 2 * s.E.length) le_rfl (by omega)
      have g1 := dsplit_dartOf_new (h.step .east) hn (x := 2 * s.E.length + 1) (by omega) (by omega)
      have hlist : (s.UL.map (2 * ·) ++ [2 * s.E.length, 2 * s.E.length + 1] ++
          s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)).map
            (fun x => dsplit hn (dartOf (h.step .east) x)) =
          (kmapQ s h).UL.map Sum.inl ++
            (QMap.newF (QMap.glueN (kmapQ s h) .east) ++ QMap.newB (QMap.glueN (kmapQ s h) .east)).map
              Sum.inr ++
            ((kmapQ s h).LR.reverse.map (kmapQ s h).B.toCombinatorialMap.edgeInv ++
              (kmapQ s h).LL.reverse.map (kmapQ s h).B.toCombinatorialMap.edgeInv).map Sum.inl := by
        simp only [List.map_append]
        rw [map_g_fwd h (h.step .east) hn (l := s.UL) (fun f hf => hw.lt f (by simp [hf])),
          newF_one hN1, newB_one hN1]
        have hb1 := map_g_bwd h (h.step .east) hn (l := s.LR.reverse)
          (fun f hf => hw.lt f (by simp at hf; simp [hf]))
        have hb2 := map_g_bwd h (h.step .east) hn (l := s.LL.reverse)
          (fun f hf => hw.lt f (by simp at hf; simp [hf]))
        rw [hb1, hb2]
        simp [g0, g1, fwdList, List.map_reverse, List.map_map]
      rw [hlist]
      exact QMap.glue_east_b_cycChain (M := kmapQ s h) hglue hMUR
    · have hl2 : l ∈ s.cycles := List.mem_cons_of_mem _ hl'
      have hmap : l.map (fun x => dsplit hn (dartOf (h.step .east) x)) =
          (l.map (dartOf h)).map Sum.inl := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x hx
        exact dsplit_dartOf_old h (h.step .east) hn (CycPart.lt_of_cyc h.perm hl2 hx)
      rw [hmap]
      exact QMap.glue_other_cycChain hglue (t := .east) trivial (cycChain_faceSucc h hl2)
        (face_not_outerList h hl')

end KState

end BipolarBusemann

end
