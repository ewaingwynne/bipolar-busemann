/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideCut
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Internal.Quadrant.BeadLinkIdx

/-!
# Prop 3.7, geometry, step 12: boundary vertices of the side piece vs. `M_{0,∞}` (packet G5b; S37.6)

For the left piece `Ml` of a bead (`bdyVtxF` along `φ`) and `s < |UL|`: the `s`-th boundary vertex of
`Ml` has vertex id `leftBdyVtx ζ s`.  The same on the right with `eastVtx`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N Nl : ℕ} {M : DirectedMapWithMissing (Fin N)}
  {Ml : DirectedMapWithMissing (Fin Nl)} {ι : Fin Nl ↪ Fin N}

theorem restr_faceSucc_iter (hR : IsRestriction M Ml ι) (y : Fin Nl) (s : ℕ)
    (h : ∀ i, i ≤ s → (M.toCombinatorialMap.faceSucc)^[i] (ι y) ∈ Set.range ι) :
    ∀ i, i ≤ s → ι ((Ml.toCombinatorialMap.faceSucc)^[i] y) =
      (M.toCombinatorialMap.faceSucc)^[i] (ι y) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := ih (by omega)
    have h2 := h (i + 1) hi
    rw [Function.iterate_succ_apply', ← h1] at h2
    rw [← h1]
    exact restr_faceSucc hR _ h2

theorem restr_faceSucc_symm (hR : IsRestriction M Ml ι) (z : Fin Nl)
    (h : M.toCombinatorialMap.faceSucc.symm (ι z) ∈ Set.range ι) :
    ι (Ml.toCombinatorialMap.faceSucc.symm z) = M.toCombinatorialMap.faceSucc.symm (ι z) := by
  obtain ⟨w, hw⟩ := h
  have h1 : M.toCombinatorialMap.faceSucc (ι w) = ι z := by rw [hw]; simp
  have h2 : ι (Ml.toCombinatorialMap.faceSucc w) = M.toCombinatorialMap.faceSucc (ι w) :=
    restr_faceSucc hR w (by rw [h1]; exact ⟨z, rfl⟩)
  have h3 : Ml.toCombinatorialMap.faceSucc w = z := ι.injective (h2.trans h1)
  rw [← hw, ← h3]
  simp

theorem restr_faceSucc_symm_iter (hR : IsRestriction M Ml ι) (z : Fin Nl) (s : ℕ)
    (h : ∀ i, i ≤ s → (M.toCombinatorialMap.faceSucc.symm)^[i] (ι z) ∈ Set.range ι) :
    ∀ i, i ≤ s → ι ((Ml.toCombinatorialMap.faceSucc.symm)^[i] z) =
      (M.toCombinatorialMap.faceSucc.symm)^[i] (ι z) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := ih (by omega)
    have h2 := h (i + 1) hi
    rw [Function.iterate_succ_apply', ← h1] at h2
    rw [← h1]
    exact restr_faceSucc_symm hR _ h2

theorem ul_tail_eq (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {i : ℕ}
    (hi : i < (stageN ζ m).UL.length) :
    leftBdyVtx ζ i = some ((stageN ζ m).edge (stageN ζ m).UL[i]).tail := by
  obtain ⟨e, v, w, hue, -, hv, -, he1, -⟩ := leftBdy_path hg.1 hg.2 i
  have h1 := ulEntry_at_cut hg.1 hc.1 hc.2 hi
  rw [hue, List.getElem?_eq_getElem hi] at h1
  have h2 : e = (stageN ζ m).UL[i] := (Option.some.inj h1)
  have hlt : e < (stageN ζ m).E.length := by
    have := (inv_stageN ζ m).wf.lt ((stageN ζ m).UL[i]) (by simp)
    rw [h2]; exact this
  rw [edgeEnd_tail_eq ζ hlt, Option.some.injEq] at he1
  rw [hv, ← he1, h2]

theorem lr_tail_eq (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) {m : ℕ} {j : ℕ}
    (hj : j < (stageN ζ m).LR.length) :
    eastVtx ζ j = some ((stageN ζ m).edge (stageN ζ m).LR[j]).tail := by
  obtain ⟨e, v, w, hue, -, hv, -, he1, -⟩ := rightBdy_path hR j
  have h1 := lrEntry_eq ζ hj
  rw [hue] at h1
  have h2 : e = (stageN ζ m).LR[j] := (Option.some.inj h1)
  have hlt : e < (stageN ζ m).E.length := by
    have := (inv_stageN ζ m).wf.lt ((stageN ζ m).LR[j]) (by simp)
    rw [h2]; exact this
  rw [edgeEnd_tail_eq ζ hlt, Option.some.injEq] at he1
  rw [hv, ← he1, h2]

theorem left_link (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) (K : KIso (stageN ζ m) M)
    (hb : IsBipolar M) (hbl : IsBipolar Ml) (hR : IsRestriction M Ml ι) {g : List (Fin N)}
    (hF1 : ∀ d', Ml.IsOuter d' ↔ ι d' ∈ M.ulDarts ∨ M.edgeInv (ι d') ∈ g)
    (hF2 : M.ulDarts ⊆ Set.range ι) (hF3 : ∀ w, IsSourceV Ml w ↔ IsSourceV M (vmap hR w))
    (s : ℕ) (hs : s < (stageN ζ m).UL.length) :
    ∃ yl, bdyDartF true Ml yl ∧ (K.e (ι yl)).1 = 2 * (stageN ζ m).UL[0]'(by omega) ∧
      bdyVtxZ ζ true s = some (phiV K hR
        (dartTailVertex Ml ((Ml.toCombinatorialMap.faceSucc)^[s] yl))) ∧
      ∀ u, bdyVtxF Ml true s u ↔
        u = dartTailVertex Ml ((Ml.toCombinatorialMap.faceSucc)^[s] yl) := by
  have hUL : 0 < (stageN ζ m).UL.length := by omega
  have hoc := outerCycle_cut hg.1 hc.1 (m := m)
  have hlt0 : (stageN ζ m).UL[0] < (stageN ζ m).E.length :=
    (inv_stageN ζ m).wf.lt _ (by simp)
  have hlt : ∀ i (hi : i < (stageN ζ m).UL.length), (stageN ζ m).UL[i] < (stageN ζ m).E.length :=
    fun i hi => (inv_stageN ζ m).wf.lt _ (by simp)
  set y' : Fin N := K.e.symm ⟨2 * (stageN ζ m).UL[0], by omega⟩ with hy'def
  have hy' : (K.e y').1 = 2 * (stageN ζ m).UL[0] := congrArg Subtype.val (K.e.apply_symm_apply _)
  have run := run_left hg.1 hc.1 K hUL hy'
  have hul : ∀ i (hi : i < (stageN ζ m).UL.length),
      (M.toCombinatorialMap.faceSucc)^[i] y' ∈ M.ulDarts := by
    intro i hi
    set z := (M.toCombinatorialMap.faceSucc)^[i] y'
    have hz := run i hi
    refine ⟨hb.noMissing z, ?_, ?_⟩
    · exact tail_of_dartSide_false hg.1 hc.1 K (by unfold dartSide; rw [hz]; simp)
    · refine (outer_iff_mem K z).mpr ?_
      rw [hz, hoc]
      simp only [List.mem_append, List.mem_map]
      exact Or.inl ⟨_, List.getElem_mem hi, rfl⟩
  have hex : ∀ i (hi : i < (stageN ζ m).UL.length),
      (M.toCombinatorialMap.faceSucc)^[i] y' ∈ Set.range ι := fun i hi => hF2 (hul i hi)
  obtain ⟨yl, hyl⟩ := hex 0 hUL
  simp only [Function.iterate_zero, id_eq] at hyl
  have hiter := restr_faceSucc_iter hR yl s (by
    intro i hi; rw [hyl]; exact hex i (by omega))
  have hz0 : (K.e (ι yl)).1 = 2 * (stageN ζ m).UL[0] := by rw [hyl]; exact hy'
  have hbd : bdyDartF true Ml yl := by
    refine ⟨(hF1 yl).mpr (Or.inl (by rw [hyl]; exact hul 0 hUL)), ?_, ?_, ?_⟩
    · intro hm; exact hb.noMissing (ι yl) ((hR.2.2.1 yl).mp hm)
    · exact (hR.2.2.2 yl).mpr (by rw [hyl]; exact (hul 0 hUL).2.1)
    · refine (hF3 _).mpr ?_
      rw [vmap_tail]
      refine (isSourceV_iff_vid hg.1 hc.1 K _).mpr ?_
      rw [vid_tail, hz0, KState.vt_fwd]
      have := ul_tail_eq hg hc hUL
      rw [leftBdy_zero] at this
      exact (Option.some.inj this).symm
  have hv : bdyVtxZ ζ true s = some (phiV K hR
        (dartTailVertex Ml ((Ml.toCombinatorialMap.faceSucc)^[s] yl))) := by
    unfold bdyVtxZ
    simp only [↓reduceIte]
    rw [ul_tail_eq hg hc hs]
    unfold phiV
    rw [vmap_tail, vid_tail, hiter s le_rfl, hyl, run s hs, KState.vt_fwd]
  refine ⟨yl, hbd, hz0, hv, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have := bdyDartF_unique hbl true hy hbd
    simp only [↓reduceIte, this]
  · intro hu
    exact ⟨yl, hbd, by simpa using hu⟩

theorem right_link (hg : BeadGood ζ) (hRinf : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) {m : ℕ}
    (hc : IsCut ζ m) (K : KIso (stageN ζ m) M)
    (hb : IsBipolar M) (hbr : IsBipolar Ml) (hR : IsRestriction M Ml ι) {g : List (Fin N)}
    (hF1 : ∀ d', Ml.IsOuter d' ↔ ι d' ∈ M.lrDarts ∨ ι d' ∈ g)
    (hF2 : M.lrDarts ⊆ Set.range ι) (hF3 : ∀ w, IsSourceV Ml w ↔ IsSourceV M (vmap hR w))
    (hUL : 0 < (stageN ζ m).UL.length) (s : ℕ) (hs : s < (stageN ζ m).LR.length) :
    ∃ zr, bdyDartF false Ml zr ∧
      (K.e (ι zr)).1 = 2 * (stageN ζ m).LR[0]'(by omega) + 1 ∧
      bdyVtxZ ζ false s = some (phiV K hR
        (dartHeadVertex Ml ((Ml.toCombinatorialMap.faceSucc.symm)^[s] zr))) ∧
      ∀ u, bdyVtxF Ml false s u ↔
        u = dartHeadVertex Ml ((Ml.toCombinatorialMap.faceSucc.symm)^[s] zr) := by
  have hoc := outerCycle_cut hg.1 hc.1 (m := m)
  have hlt0 : (stageN ζ m).UL[0] < (stageN ζ m).E.length :=
    (inv_stageN ζ m).wf.lt _ (by simp)
  set y' : Fin N := K.e.symm ⟨2 * (stageN ζ m).UL[0], by omega⟩ with hy'def
  have hy' : (K.e y').1 = 2 * (stageN ζ m).UL[0] := congrArg Subtype.val (K.e.apply_symm_apply _)
  have run := run_right hg.1 hc.1 K hUL hy'
  set z' : Fin N := M.toCombinatorialMap.faceSucc.symm y' with hz'
  have hrun : ∀ j (hj : j < (stageN ζ m).LR.length),
      (K.e ((M.toCombinatorialMap.faceSucc.symm)^[j] z')).1 = 2 * (stageN ζ m).LR[j] + 1 := by
    intro j hj
    have := run j hj
    rw [Function.iterate_succ_apply] at this
    exact this
  have hlr : ∀ j (hj : j < (stageN ζ m).LR.length),
      (M.toCombinatorialMap.faceSucc.symm)^[j] z' ∈ M.lrDarts := by
    intro j hj
    set z := (M.toCombinatorialMap.faceSucc.symm)^[j] z'
    have hz := hrun j hj
    refine ⟨hb.noMissing z, ?_, ?_⟩
    · intro ht
      have := (K.tail z).mp ht
      have := ((KState.presentFwd_iff (K.e z).2).mp this).1
      rw [hz] at this
      omega
    · refine (outer_iff_mem K z).mpr ?_
      rw [hz, hoc]
      simp only [List.mem_append, List.mem_map, List.mem_reverse]
      exact Or.inr ⟨_, List.getElem_mem hj, rfl⟩
  have hex : ∀ j (hj : j < (stageN ζ m).LR.length),
      (M.toCombinatorialMap.faceSucc.symm)^[j] z' ∈ Set.range ι := fun j hj => hF2 (hlr j hj)
  obtain ⟨zr, hzr⟩ := hex 0 (by omega)
  simp only [Function.iterate_zero, id_eq] at hzr
  have hiter := restr_faceSucc_symm_iter hR zr s (by
    intro i hi; rw [hzr]; exact hex i (by omega))
  have hbd : bdyDartF false Ml zr := by
    refine ⟨(hF1 zr).mpr (Or.inl (by rw [hzr]; exact hlr 0 (by omega))), ?_, ?_, ?_⟩
    · intro hm; exact hb.noMissing (ι zr) ((hR.2.2.1 zr).mp hm)
    · intro ht
      have := (hR.2.2.2 zr).mp ht
      rw [hzr] at this
      exact (hlr 0 (by omega)).2.1 this
    · refine (hF3 _).mpr ?_
      rw [vmap_head]
      refine (isSourceV_iff_vid hg.1 hc.1 K _).mpr ?_
      rw [vid_head, hzr]
      have h0 := hrun 0 (by omega)
      simp only [Function.iterate_zero, id_eq] at h0
      rw [h0, KState.en_bwd]
      have := lr_tail_eq hRinf (m := m) (j := 0) (by omega)
      rw [show eastVtx ζ 0 = some 0 from by simp [eastVtx, endId_zero_false]] at this
      exact (Option.some.inj this).symm
  have hv : bdyVtxZ ζ false s = some (phiV K hR
        (dartHeadVertex Ml ((Ml.toCombinatorialMap.faceSucc.symm)^[s] zr))) := by
    unfold bdyVtxZ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lr_tail_eq hRinf hs]
    unfold phiV
    rw [vmap_head, vid_head, hiter s le_rfl, hzr, hrun s hs, KState.en_bwd]
  have hz0 : (K.e (ι zr)).1 = 2 * (stageN ζ m).LR[0]'(by omega) + 1 := by
    rw [hzr]
    have h0 := hrun 0 (by omega)
    simpa using h0
  refine ⟨zr, hbd, hz0, hv, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have := bdyDartF_unique hbr false hy hbd
    simp only [Bool.false_eq_true, ↓reduceIte, this]
  · intro hu
    exact ⟨zr, hbd, by simpa using hu⟩

end BipolarBusemann.Internal.Quadrant

end
