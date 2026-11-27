module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Frozen.Infinite.CutVertex
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.ulEntry
public import BipolarBusemann.Frozen.Infinite.lrEntry
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Quadrant.quadA
public import BipolarBusemann.Frozen.Quadrant.quadB

/-!
# Lemma 3.8 (forward direction): `A_n ∩ B_n` makes `λ̂_n^-` a new cut vertex

Deterministic, on the walk condition `L̂ ≥ 0` (the only a.s. condition needed for this direction).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem edgeEnd_eq (ζ : ℕ → Step) {n e : ℕ} (he : e < (stageN ζ n).E.length) (σ : Bool) :
    edgeEnd ζ e σ = some (if σ then ((stageN ζ n).edge e).head else ((stageN ζ n).edge e).tail) := by
  unfold edgeEnd
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := stageN_edge_old ζ hk he
  rw [List.getElem?_eq_getElem h1, Option.map_some, ← KState.edge_of_lt _ h1]
  cases σ <;> simp [h2, h3]

theorem lrEntry_eq (ζ : ℕ → Step) {m i : ℕ} (hi : i < (stageN ζ m).LR.length) :
    lrEntry ζ i = some (stageN ζ m).LR[i] := by
  unfold lrEntry
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨t, ht⟩ := lemma_2_7_mono_LR ζ hk
  rw [← ht, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem ulEntry_eq (ζ : ℕ → Step) {n i e : ℕ} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hB : ∀ j, n ≤ j → (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1) (hi : (i : ℤ) < (ZwalkN ζ n).1) (he : (stageN ζ n).UL[i]? = some e) :
    ulEntry ζ i = some e := by
  unfold ulEntry
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  exact ⟨n, fun k hk => by rw [UL_stable hL hB hi k hk, he]⟩

theorem endId_zero_false (ζ : ℕ → Step) : endId ζ 0 false = 0 := by
  simp [endId, stageN, KState.init, KState.active, KState.edge]

/-- **Lemma 3.8, forward direction** (deterministic, on the walk condition `L̂ ≥ 0`): if `A_n ∩ B_n`
occurs then `λ̂_n^-` is a cut vertex of the quadrant map and differs from `λ̂_j^-` for all `j < n`. -/
theorem lemma_3_8_forward {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {n : ℕ}
    (hA : ζ ∈ quadA n) (hB : ζ ∈ quadB n) :
    CutVertex ζ (endId ζ n false) ∧ ∀ j < n, endId ζ j false ≠ endId ζ n false := by
  rcases n with _ | m
  · exact ⟨⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  simp only [quadA, quadB, Set.mem_ofPred_eq] at hA hB
  have hS : KState.Inv (stageN ζ m) := inv_stageN ζ m
  have hq : QInv (stageN ζ m) := qinv_stageN ζ m
  have hw := hS.wf
  -- the step `m → m + 1` is an east step on an empty upper-right boundary
  have hR1 := hA m (Nat.lt_succ_self m)
  have hsucc := congrArg Prod.snd (ZwalkN_succ ζ m)
  have hzm : ζ m = Step.east := by
    cases hz : ζ m with
    | east => rfl
    | face x y =>
      rw [hz] at hsucc
      simp only [Step.vec, Prod.snd_add] at hsucc
      omega
  rw [hzm] at hsucc
  simp only [Step.vec, Prod.snd_add] at hsucc
  have hUR : (stageN ζ m).UR = [] := by
    have h := (lengths_stageN ζ m).2.2
    rw [walkMin_eq_last (f := fun j => (ZwalkN ζ j).2) m (fun j hj => by
      rcases Nat.lt_or_ge j m with hjm | hjm
      · have := hA j (by omega)
        omega
      · have : j = m := by omega
        subst this
        exact le_refl _)] at h
    exact List.length_eq_zero_iff.mp (by omega)
  have hstep : stageN ζ (m + 1) = (stageN ζ m).stepEast := by
    show (stageN ζ m).step (ζ m) = _
    rw [hzm]; rfl
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields _ hUR
  rw [← hstep] at hE hUL hUR' hLR hLL hnv
  set S := stageN ζ m with hSdef
  set S' := stageN ζ (m + 1) with hS'def
  have hS' : KState.Inv S' := inv_stageN ζ (m + 1)
  have hq' : QInv S' := qinv_stageN ζ (m + 1)
  have hact' : S'.active = S.E.length := by
    apply active_eq; rw [hUL]; simp
  have hnew : S'.edge S.E.length = ⟨(S.edge S.active).head, S.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hendId : endId ζ (m + 1) false = (S.edge S.active).head := by
    have h1 : endId ζ (m + 1) false = (S'.edge S'.active).tail := by simp [endId, hS'def]
    rw [h1, hact', hnew]
  set w := (S.edge S.active).head with hwdef
  have hurV : KState.urV S = [w] := by simp [KState.urV, hUR, hwdef]
  rw [hendId]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- left boundary
    have hlen' : (S'.UL.length : ℤ) = (ZwalkN ζ (m + 1)).1 + 1 := (lengths_nonneg hL (m + 1)).2
    have hULne : 0 < S.UL.length := List.length_pos_iff.mpr hw.ne
    have hlenUL : S'.UL.length = S.UL.length + 1 := by simp [hUL]
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (ZwalkN ζ (m + 1)).1 = (i : ℤ) + 1 :=
      ⟨((ZwalkN ζ (m + 1)).1 - 1).toNat, by omega⟩
    have hSlen : S.UL.length = i + 1 := by omega
    refine ⟨i + 1, ?_⟩
    have hsome : S'.UL[i]? = some S.UL[i] := by
      rw [hUL, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    have hlast : S'.UL[i + 1]? = some S.E.length := by
      rw [hUL, List.getElem?_append_right (by omega), show i + 1 - S.UL.length = 0 by omega]
      simp
    have hlt : S.UL[i] < S'.E.length := hS'.wf.lt _ (by
      have : S.UL[i] ∈ S'.UL := List.mem_of_getElem? hsome
      simp [this])
    show (ulEntry ζ i).bind (fun e => edgeEnd ζ e true) = some w
    rw [ulEntry_eq ζ hL hB (by omega) hsome, Option.bind_some, edgeEnd_eq ζ hlt true]
    simp only [ite_true]
    rw [hq'.ulchain i _ _ hsome hlast, hnew]
  · -- right boundary
    have hp : 0 < S.LR.length := List.length_pos_iff.mpr hS.lrne
    obtain ⟨q, hqp⟩ : ∃ q, S.LR.length = q + 1 := ⟨S.LR.length - 1, by omega⟩
    refine ⟨q + 1, ?_⟩
    have hq1 : q < S.LR.length := by omega
    have hmem : S.LR[q] ∈ S.LR ++ S.UL := by simp
    have hlt : S.LR[q] < S.E.length := hw.lt _ (by simp)
    have hlast : S.LR.getLast? = some S.LR[q] := by
      rw [List.getLast?_eq_getElem?]
      rw [show S.LR.length - 1 = q by omega, List.getElem?_eq_getElem hq1]
    show (lrEntry ζ q).bind (fun e => edgeEnd ζ e true) = some w
    rw [lrEntry_eq ζ hq1, Option.bind_some, edgeEnd_eq ζ hlt true]
    simp only [ite_true]
    rw [hq.lrend _ w hlast (by rw [hurV]; rfl)]
  · -- distinctness
    intro j hj hjw
    have hjm : j ≤ m := by omega
    have hSj := inv_stageN ζ j
    have hmem := hSj.wf.active_mem
    have hf1 : (stageN ζ j).active < (stageN ζ j).E.length :=
      hSj.wf.lt _ (by simp [hmem])
    have hf2 : ((stageN ζ j).edge (stageN ζ j).active).missing = false := hSj.wf.ul _ hmem
    obtain ⟨g1, g2, g3, g4⟩ := stageN_edge_old ζ hjm hf1
    have := hS.snk_pres _ g1 (g4 hf2)
    apply this
    rw [g2]
    have hjw' : ((stageN ζ j).edge (stageN ζ j).active).tail = w := hjw
    rw [hjw', hurV]
    simp

end BipolarBusemann.Internal.Quadrant

end
