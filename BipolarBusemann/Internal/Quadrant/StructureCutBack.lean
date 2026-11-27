module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutStage
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Frozen.Infinite.CutVertex
public import BipolarBusemann.Frozen.Infinite.endId

/-!
# Lemma 3.8, backward half (packet G1), first part

Let `n = m + 1 ≥ 1` and assume `λ̂_n^-` is a cut vertex different from all `λ̂_j^-`, `j < n`.  Then
the step `m` is `(1, -1)` and the upper-right boundary of the stage `m` is empty (so `A_n` holds).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The terminal vertex of the active edge is not on the lower-right boundary if the upper-right
boundary is nonempty. -/
theorem not_onLR_ft {s : KState} (h : KState.Inv s) (hq : QInv s) (hq2 : QInv2 s) (hUR : s.UR ≠ []) :
    ¬ OnLR s (s.edge s.active).head := by
  have hw := h.wf
  rintro ⟨e, he, hev⟩
  have helt : e < s.E.length := hw.lt e (by simp [he])
  have hmiss := hw.lr e he
  have hft : (s.edge s.active).head ∈ KState.urV s := by simp [KState.urV]
  rcases hev with h1 | h1
  · exact h.snk_pres e helt hmiss (by rw [h1]; exact hft)
  · -- `e` is either followed by another lower-right edge or is the last one
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
    by_cases hnext : i + 1 < s.LR.length
    · have hch := hq2.lrchain i s.LR[i] s.LR[i+1] (List.getElem?_eq_getElem hi)
        (List.getElem?_eq_getElem hnext)
      have hlt : s.LR[i+1] < s.E.length := hw.lt _ (by simp [List.getElem_mem hnext])
      have hm2 := hw.lr _ (List.getElem_mem hnext)
      refine h.snk_pres _ hlt hm2 ?_
      rw [← hch, hie, h1]; exact hft
    · have hlast : s.LR.getLast? = some e := by
        rw [List.getLast?_eq_getElem?]
        have : s.LR.length - 1 = i := by omega
        rw [this, List.getElem?_eq_getElem hi, hie]
      obtain ⟨e0, UR', hUR'⟩ := List.exists_cons_of_ne_nil hUR
      have hurV : KState.urV s = (s.edge s.active).head :: (s.edge e0).head ::
          UR'.map (fun e => (s.edge e).head) := by simp [KState.urV, hUR']
      have hne : KState.urV s ≠ [] := by simp [KState.urV]
      obtain ⟨z, hz0⟩ : ∃ z, (KState.urV s).getLast? = some z := by
        cases hh : (KState.urV s).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hne
        | some a => exact ⟨a, rfl⟩
      have hendz := hq.lrend e z hlast hz0
      have hnd := h.ur_nodup
      rw [hurV] at hnd hz0
      rw [List.getLast?_cons_cons] at hz0
      have hzm := List.mem_of_getLast? hz0
      have hnot := (List.nodup_cons.mp hnd).1
      apply hnot
      rw [← h1, hendz]
      exact hzm

theorem stageN_succ_eq_stepFace {ζ : ℕ → Step} {m x y : ℕ} (hz : ζ m = Step.face x y) :
    stageN ζ (m + 1) = (stageN ζ m).stepFace x y := by
  show (stageN ζ m).step (ζ m) = _
  rw [hz]; rfl

/-- If `λ̂_{m+1}^-` differs from all earlier `λ̂_j^-`, then step `m` is `(1, -1)`. -/
theorem step_east_of_distinct {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hdist : ∀ j < m + 1, endId ζ j false ≠ endId ζ (m + 1) false) : ζ m = Step.east := by
  by_contra hne
  obtain ⟨x, y, hz⟩ : ∃ x y, ζ m = Step.face x y := by
    cases h : ζ m with
    | east => exact absurd h hne
    | face x y => exact ⟨x, y, rfl⟩
  have hS := inv_stageN ζ m
  have hw := hS.wf
  have hs := stageN_succ_eq_stepFace hz
  have hlen := (lengths_nonneg hL m).2
  have hL1 := hL (m + 1)
  have hsucc := congrArg Prod.fst (ZwalkN_succ ζ m)
  rw [hz] at hsucc
  simp only [Step.vec, Prod.fst_add] at hsucc
  have hfm : KState.fm (stageN ζ m) x = 0 := by
    simp only [KState.fm, KState.faceM]
    omega
  have hact : ((stageN ζ m).stepFace x y).active = (stageN ζ m).E.length + KState.fm (stageN ζ m) x := by
    apply active_eq; rw [KState.stepFace_UL]; simp
  have hend : endId ζ (m + 1) false = KState.fu (stageN ζ m) x := by
    have h1 : endId ζ (m + 1) false = ((stageN ζ (m + 1)).edge (stageN ζ (m + 1)).active).tail := by
      simp [endId]
    rw [h1, hs, hact, KState.face_lam, KState.faceLam]
    simp [hfm]
  have hjk : KState.fj (stageN ζ m) x < (stageN ζ m).UL.length :=
    KState.faceJ_lt x (List.length_pos_iff.mpr hw.ne)
  set e' := (stageN ζ m).UL[KState.fj (stageN ζ m) x] with he'
  have hfu' : KState.fu (stageN ζ m) x = ((stageN ζ m).edge e').tail := by
    unfold KState.fu
    rw [List.drop_eq_getElem_cons hjk]
    rfl
  have hmem : e' ∈ (stageN ζ m).UL := List.getElem_mem hjk
  have helt : e' < (stageN ζ m).E.length := hw.lt e' (by simp [hmem])
  obtain ⟨i, him, hi⟩ := KState.present_is_lam ζ m e' helt (hw.ul e' hmem)
  apply hdist i (by omega)
  rw [hend, hfu', endId_false_eq, hi]
  obtain ⟨-, h2, -⟩ := stageN_edge_old ζ him (hi ▸ KState.lamId_lt ζ i)
  exact h2.symm

/-- `A_{m+1}` from an empty upper-right boundary at stage `m` and an east step. -/
theorem quadA_of_UR_nil {ζ : ℕ → Step} {m : ℕ} (hUR : (stageN ζ m).UR = [])
    (hz : ζ m = Step.east) : ζ ∈ quadA (m + 1) := by
  intro j hj
  have h3 := (lengths_stageN ζ m).2.2
  rw [hUR] at h3
  have hmin := walkMin_le (fun i => (ZwalkN ζ i).2) (show j ≤ m by omega)
  have h2 := congrArg Prod.snd (ZwalkN_succ ζ m)
  rw [hz] at h2
  simp only [Step.vec, Prod.snd_add] at h2
  simp only [List.length_nil, Nat.cast_zero] at h3
  omega

/-- The upper-right boundary before the east step at a cut vertex is empty. -/
theorem UR_nil_of_cut {ζ : ℕ → Step}
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) {m : ℕ}
    (hz : ζ m = Step.east) (hcut : CutVertex ζ (endId ζ (m + 1) false))
    (hdist : ∀ j < m + 1, endId ζ j false ≠ endId ζ (m + 1) false) :
    (stageN ζ m).UR = [] := by
  by_contra hne
  obtain ⟨e0, UR', hUR⟩ := List.exists_cons_of_ne_nil hne
  have hS := inv_stageN ζ m
  have hw := hS.wf
  have hs := stageN_succ_eq_stepEast hz
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields _ e0 UR' hUR
  obtain ⟨hth, -⟩ := KState.stepEast_cons_edge hw hUR
  have hact : (stageN ζ m).stepEast.active = e0 := by
    apply active_eq; rw [hUL]; simp
  have hc : endId ζ (m + 1) false = ((stageN ζ m).edge (stageN ζ m).active).head := by
    have h1 : endId ζ (m + 1) false = ((stageN ζ (m + 1)).edge (stageN ζ (m + 1)).active).tail := by
      simp [endId]
    rw [h1, hs, hact, (hth e0).1, Inv.ur_first hS hUR]
  obtain ⟨j, hj⟩ := hcut.2
  rcases j with _ | t
  · apply hdist 0 (by omega)
    have : eastVtx ζ 0 = some (endId ζ 0 false) := rfl
    rw [this] at hj
    exact Option.some.inj hj
  · have hR := R_unbounded_of_cutTimes hinf
    obtain ⟨n1, hn1⟩ := exists_stage_LR_ge hR t
    obtain ⟨k, hk1, hk2⟩ : ∃ k, n1 ≤ k ∧ m ≤ k := ⟨max n1 m, le_max_left _ _, le_max_right _ _⟩
    have hlk : t + 1 ≤ (stageN ζ k).LR.length := by
      have := (lemma_2_7_mono_LR ζ hk1).length_le
      omega
    obtain ⟨e, hLRt, -, -, -, -, -, hv, -, -⟩ :=
      rightBdy_stage (ζ := ζ) (n := k) (t := t) (by omega)
    rw [hj] at hv
    have hcv := Option.some.inj hv
    have hlt : ((stageN ζ m).edge (stageN ζ m).active).head < (stageN ζ m).nv :=
      (hw.edge_lt (hw.lt _ (by simp [hw.active_mem]))).2
    have honk : OnLR (stageN ζ k) ((stageN ζ m).edge (stageN ζ m).active).head := by
      refine ⟨e, List.mem_of_getElem? hLRt, Or.inr ?_⟩
      rw [← hc, ← hcv]
    exact not_onLR_ft hS (qinv_stageN ζ m) (qinv2_stageN ζ m) hne (onLR_stageN hk2 honk hlt)

/-- A vertex that is not on the upper boundary of a stage is not on it later (unless new). -/
theorem not_onUpper_later {ζ : ℕ → Step} {j k v : ℕ} (hjk : j ≤ k) (hvj : v < (stageN ζ j).nv)
    (hv : ¬ OnUpper (stageN ζ j) v) : ¬ OnUpper (stageN ζ k) v :=
  fun h => hv (onUpper_stageN hjk h hvj)

/-- `B_{m+1}` from the cut property data: if `L̂` ever dropped below `L̂(m+1)`, the cut vertex
would leave the upper boundary for good, hence the left boundary. -/
theorem quadB_of_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east)
    (hcut : CutVertex ζ (endId ζ (m + 1) false)) : ζ ∈ quadB (m + 1) := by
  by_contra hB
  have hS := inv_stageN ζ m
  have hw := hS.wf
  have hs := stageN_succ_eq_stepEast hz
  have hc : endId ζ (m + 1) false = ((stageN ζ m).edge (stageN ζ m).active).head := by
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields _ hUR
    have new : (stageN ζ m).stepEast.edge (stageN ζ m).E.length =
        ⟨((stageN ζ m).edge (stageN ζ m).active).head, (stageN ζ m).nv, false⟩ := by
      rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
      simp
    have hact : (stageN ζ m).stepEast.active = (stageN ζ m).E.length := by
      apply active_eq; rw [hUL]; simp
    have h1 : endId ζ (m + 1) false = ((stageN ζ (m + 1)).edge (stageN ζ (m + 1)).active).tail := by
      simp [endId]
    rw [h1, hs, hact, new]
  set c := ((stageN ζ m).edge (stageN ζ m).active).head with hcdef
  have hcN : c < (stageN ζ m).nv := (hw.edge_lt (hw.lt _ (by simp [hw.active_mem]))).2
  have hℓ : ((stageN ζ m).UL.length : ℤ) = (ZwalkN ζ (m + 1)).1 := by
    have h1 := (lengths_nonneg hL m).2
    have h2 := congrArg Prod.fst (ZwalkN_succ ζ m)
    rw [hz] at h2
    simp only [Step.vec, Prod.fst_add] at h2
    omega
  have hex : ∃ j, m + 1 ≤ j ∧ (ZwalkN ζ j).1 < (ZwalkN ζ (m + 1)).1 := by
    simp only [quadB, Set.mem_ofPred_eq, not_forall, not_le] at hB
    obtain ⟨j, hj, hlt⟩ := hB
    exact ⟨j, hj, hlt⟩
  classical
  obtain ⟨j0, hj0spec, hj0min⟩ : ∃ j0, (m + 1 ≤ j0 ∧ (ZwalkN ζ j0).1 < (ZwalkN ζ (m + 1)).1) ∧
      ∀ i, i < j0 → ¬ (m + 1 ≤ i ∧ (ZwalkN ζ i).1 < (ZwalkN ζ (m + 1)).1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hj0gt : m + 1 < j0 := by
    by_contra hcon
    have : j0 = m + 1 := le_antisymm (by omega) hj0spec.1
    have h2 := hj0spec.2
    rw [this] at h2
    exact lt_irrefl _ h2
  obtain ⟨k, rfl⟩ : ∃ k, j0 = k + 1 := ⟨j0 - 1, by omega⟩
  have hwin : ∀ i, m + 1 ≤ i → i ≤ k → (stageN ζ m).UL.length < (stageN ζ i).UL.length := by
    intro i hi1 hi2
    have := hj0min i (by omega)
    have h3 := UL_length_stageN hL i
    simp only [not_and, not_lt] at this
    have := this hi1
    omega
  have hCI := cutInv_stageN hUR hz (show m + 1 ≤ k by omega) hwin
  have hSk := inv_stageN ζ k
  have hwk := hSk.wf
  have hqk := qinv_stageN ζ k
  have hnvk : (stageN ζ m).nv ≤ (stageN ζ k).nv := nv_stageN_mono ζ (by omega)
  -- the step `k` is a face step
  obtain ⟨x, y, hzk⟩ : ∃ x y, ζ k = Step.face x y := by
    cases h : ζ k with
    | east =>
      exfalso
      have h1 := congrArg Prod.fst (ZwalkN_succ ζ k)
      rw [h] at h1
      simp only [Step.vec, Prod.fst_add] at h1
      have h2 := hwin k (by omega) le_rfl
      have h3 := UL_length_stageN hL k
      have h4 := hj0spec.2
      omega
    | face x y => exact ⟨x, y, rfl⟩
  have hs' := stageN_succ_eq_stepFace hzk
  -- position data
  have hℓpos : 0 < (stageN ζ m).UL.length := List.length_pos_iff.mpr hw.ne
  have hlt_k : (stageN ζ m).UL.length < (stageN ζ k).UL.length := hwin k (by omega) le_rfl
  have hjf : KState.fj (stageN ζ k) x < (stageN ζ m).UL.length := by
    have h1 := hj0spec.2
    have h2 := UL_length_stageN hL (k + 1)
    have h3 : (stageN ζ (k + 1)).UL.length = KState.fj (stageN ζ k) x + 1 := by
      rw [hs', KState.stepFace_UL]
      simp only [List.length_append, List.length_take, List.length_singleton]
      have := KState.faceJ_lt (k := (stageN ζ k).UL.length) x (by omega)
      unfold KState.fj
      omega
    omega
  have hjk : KState.fj (stageN ζ k) x < (stageN ζ k).UL.length := by omega
  -- the edge at position `ℓ - 1` is the active edge of stage `m`
  have hlastm := UL_last_active hw.ne
  have hpos1 : (stageN ζ k).UL[(stageN ζ m).UL.length - 1]? = some (stageN ζ m).active := by
    rw [hCI.u0 _ (by omega)]; exact hlastm
  obtain ⟨eℓ, heℓ⟩ : ∃ e, (stageN ζ k).UL[(stageN ζ m).UL.length]? = some e :=
    ⟨_, List.getElem?_eq_getElem hlt_k⟩
  have hchain := hqk.ulchain ((stageN ζ m).UL.length - 1) _ eℓ hpos1
    (by rw [Nat.sub_add_cancel hℓpos]; exact heℓ)
  have hact_m_lt : (stageN ζ m).active < (stageN ζ m).E.length :=
    hw.lt _ (by simp [hw.active_mem])
  have hhead_k : ((stageN ζ k).edge (stageN ζ m).active).head = c := by
    obtain ⟨-, -, h3, -⟩ := stageN_edge_old ζ (show m ≤ k by omega) hact_m_lt
    exact h3
  have htail_eℓ : ((stageN ζ k).edge eℓ).tail = c := by rw [← hhead_k, hchain]
  -- tails of the first `ℓ` edges differ from `c`
  have hlinks : ∀ f ∈ (stageN ζ k).UL, f < (stageN ζ k).E.length ∧
      ((stageN ζ k).edge f).missing = false :=
    fun f hf => ⟨hwk.lt f (by simp [hf]), hwk.ul f hf⟩
  have hne : ∀ p e', p < (stageN ζ m).UL.length → (stageN ζ k).UL[p]? = some e' →
      ((stageN ζ k).edge e').tail ≠ c := by
    intro p e' hp he' htc
    have := tails_inj (KState.good_stageN ζ k).acyc _ hlinks hqk.ulchain he' heℓ
      (htc.trans htail_eℓ.symm)
    omega
  -- `c` is not on the upper boundary of stage `k + 1`
  have hno : ¬ OnUpper (stageN ζ (k + 1)) c := by
    rw [hs']
    have hold : ∀ f, f < (stageN ζ k).E.length →
        ((stageN ζ k).stepFace x y).edge f = (stageN ζ k).edge f :=
      fun f hf => KState.face_old _ x y hf
    have hlamF := KState.face_lam (stageN ζ k) x y
    have hlast : (stageN ζ k).UL[(stageN ζ k).UL.length - 1]? = some (stageN ζ k).active :=
      UL_last_active hwk.ne
    have hftN : (stageN ζ m).nv ≤ KState.ft (stageN ζ k) :=
      (hCI.u1 _ _ (by omega) hlast).1
    have hfuN : KState.fu (stageN ζ k) x ≠ c := by
      unfold KState.fu
      rw [List.drop_eq_getElem_cons hjk]
      exact hne _ _ hjf (List.getElem?_eq_getElem hjk)
    rintro (⟨f, hf, hfv⟩ | hv)
    · rw [KState.stepFace_UL] at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, hp, hpf⟩ := List.getElem_of_mem hf
        simp only [List.length_take] at hp
        have hp1 : p < KState.fj (stageN ζ k) x := by omega
        have hf' : (stageN ζ k).UL[p]? = some f := by
          rw [← hpf, List.getElem_take]
          exact List.getElem?_eq_getElem (by omega)
        have hflt : f < (stageN ζ k).E.length := hwk.lt f (by simp [List.mem_of_getElem? hf'])
        rw [hold f hflt] at hfv
        rcases hfv with h1 | h1
        · exact hne p f (by omega) hf' h1
        · have hnext : (stageN ζ k).UL[p + 1]? = some (stageN ζ k).UL[p + 1] :=
            List.getElem?_eq_getElem (by omega)
          have hch := hqk.ulchain p f _ hf' hnext
          exact hne (p + 1) _ (by omega) hnext (by rw [← hch]; exact h1)
      · have hfe : f = (stageN ζ k).E.length + KState.fm (stageN ζ k) x := by simpa using hf
        subst hfe
        rw [hlamF] at hfv
        rcases hfv with h1 | h1
        · have h1' : (if 0 < KState.fm (stageN ζ k) x then (stageN ζ k).nv
              else KState.fu (stageN ζ k) x) = c := h1
          by_cases hm : 0 < KState.fm (stageN ζ k) x
          · simp only [hm, ↓reduceIte] at h1'; omega
          · simp only [hm, ↓reduceIte] at h1'; exact hfuN h1'
        · have h1' : (if 0 < y then (stageN ζ k).nv + KState.fm (stageN ζ k) x
              else KState.ft (stageN ζ k)) = c := h1
          by_cases hy : 0 < y
          · simp only [hy, ↓reduceIte] at h1'; omega
          · simp only [hy, ↓reduceIte] at h1'; omega
    · have := CutInv.urV_face hSk hCI hnvk hlt_k x y c hv
      omega
  -- conclude: `c` lies on the left boundary, hence on the upper boundary of a late stage
  obtain ⟨i, hi⟩ := hcut.1
  rw [hc] at hi
  obtain ⟨n', -, -, hBn', hKn'⟩ := exists_cutTime_L_ge hL hinf (i + 1)
  obtain ⟨n1, hn1, hlt1⟩ := hinf.exists_gt (max n' (k + 1))
  have hBn1 : ζ ∈ quadB n1 := hn1.2.2
  have hK1 : ((i + 1 : ℕ) : ℤ) ≤ (ZwalkN ζ n1).1 := le_trans hKn' (hBn' n1 (by omega))
  obtain ⟨e, he, -, -, -, -, hv, -⟩ := leftBdy_stage hL hBn1 (t := i) (by omega)
  rw [hi] at hv
  have hcv := Option.some.inj hv
  have hon : OnUpper (stageN ζ n1) c := by
    left
    exact ⟨e, List.mem_of_getElem? he, Or.inl hcv.symm⟩
  have hnv1 := nv_stageN_mono ζ (show k ≤ k + 1 by omega)
  exact hno (onUpper_stageN (show k + 1 ≤ n1 by omega) hon (by omega))

end BipolarBusemann.Internal.Quadrant

end
