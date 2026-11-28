module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreRootHat
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Internal.Quadrant.Forward

/-!
# The rightmost out-edge at the source vertex `0` (packet BD-CORE, root closure)

`RootInv s`: no missing edge starts at the vertex `0`, no edge of the left boundary of a recorded face ends at
`0`, the edge `0` is present and `0` is on the lower-right list.  It holds at every stage.  Under it the dart `0`
is the unique rightmost out-dart at the vertex `0` (`rightOut_stage_zero`), hence `rightOutHalf ζ 0 = λ_0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

/-- The invariant at the source vertex. -/
structure RootInv (s : KState) : Prop where
  miss0 : ∀ e < s.E.length, (s.edge e).missing = true → (s.edge e).tail ≠ 0
  head0 : ∀ rl ∈ s.faces, ∀ g ∈ rl.2, (s.edge g).head ≠ 0
  lr0 : 0 ∈ s.LR
  e0 : 0 < s.E.length ∧ (s.edge 0).missing = false ∧ (s.edge 0).tail = 0

theorem RootInv.init : RootInv KState.init := by
  refine ⟨?_, by simp [KState.init], by simp [KState.init], ?_⟩
  · intro e he hm
    have : e = 0 := by simpa [KState.init] using he
    subst this
    simp [KState.init, edge_def] at hm
  · simp [KState.init, edge_def]

theorem RootInv.stepEast {s : KState} (hg : Good s) (h : RootInv s) : RootInv s.stepEast := by
  have hw := hg.inv.wf
  cases hUR : s.UR with
  | nil =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
    have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := fun f hf => by
      rw [edge_def, hE, List.getElem?_append_left hf, ← edge_def s f]
    have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
    refine ⟨?_, ?_, by rw [hLR]; exact List.mem_append_left _ h.lr0, ?_⟩
    · intro e he hm
      by_cases hel : e < s.E.length
      · rw [old e hel] at hm ⊢; exact h.miss0 e hel hm
      · have : e = s.E.length := by omega
        subst this
        have : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
          rw [edge_def, hE, List.getElem?_append_right (le_refl _)]; simp
        rw [this] at hm; simp at hm
    · intro rl hrl g hg'
      rw [hfa] at hrl
      have hgl := WfP.face_lt hw hrl g (by simp [hg'])
      rw [old g hgl]; exact h.head0 rl hrl g hg'
    · have h0l := h.e0.1
      refine ⟨by omega, ?_, ?_⟩
      · rw [old 0 h.e0.1]; exact h.e0.2.1
      · rw [old 0 h.e0.1]; exact h.e0.2.2
  | cons e UR' =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
    obtain ⟨ht, hm, hlen, hme⟩ := stepEast_cons_edge hw hUR
    refine ⟨?_, ?_, by rw [hLR]; exact h.lr0, ?_⟩
    · intro f hf hmf
      rw [(ht f).1]
      by_cases hfe : f = e
      · subst hfe; rw [hme] at hmf; simp at hmf
      · rw [hm f hfe] at hmf
        exact h.miss0 f (by omega) hmf
    · intro rl hrl g hg'
      rw [hfa] at hrl
      rw [(ht g).2]; exact h.head0 rl hrl g hg'
    · have h0l := h.e0.1
      refine ⟨by omega, ?_, ?_⟩
      · by_cases h0 : (0 : ℕ) = e
        · rw [h0]; exact hme
        · rw [hm 0 h0]; exact h.e0.2.1
      · rw [(ht 0).1]; exact h.e0.2.2

theorem RootInv.stepFace {s : KState} (hg : Good s) (h : RootInv s) (x y : ℕ) :
    RootInv (s.stepFace x y) := by
  have hw := hg.inv.wf
  have hnv2 := hg.inv.nv2
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => face_old s x y hf
  have hact : (s.edge s.active).head ≠ 0 := by
    have hpres := hw.ul s.active (by
      have := hw.active_mem
      exact this)
    have h1 := hg.inv.src_pres s.active (hw.lt _ (by simp [hw.active_mem])) hpres
    intro h0
    exact h1 (by rw [h0]; exact hg.inv.zero_ss)
  have hft : ft s ≠ 0 := hact
  refine ⟨?_, ?_, by rw [stepFace_LR]; exact h.lr0, ?_⟩
  · intro e he hm
    have hlen := face_len s x y
    by_cases hel : e < s.E.length
    · rw [hold e hel] at hm ⊢; exact h.miss0 e hel hm
    · obtain ⟨i, hi⟩ : ∃ i, e = s.E.length + i := ⟨e - s.E.length, by omega⟩
      subst hi
      by_cases h1 : i < fm s x
      · rw [face_nR s x y h1] at hm ⊢
        show s.nv + i ≠ 0
        omega
      · by_cases h2 : i = fm s x
        · subst h2
          rw [face_lam] at hm
          simp [faceLam] at hm
        · obtain ⟨j, hj⟩ : ∃ j, i = fm s x + 1 + j := ⟨i - fm s x - 1, by omega⟩
          have hjy : j < y := by omega
          have e1 : s.E.length + i = s.E.length + fm s x + 1 + j := by omega
          rw [e1, face_mR s x y hjy] at hm ⊢
          show s.nv + fm s x + j ≠ 0
          omega
  · intro rl hrl g hg'
    rw [stepFace_faces] at hrl
    rcases List.mem_append.1 hrl with hrl | hrl
    · have hgl := WfP.face_lt hw hrl g (by simp [hg'])
      rw [hold g hgl]; exact h.head0 rl hrl g hg'
    · simp only [List.mem_singleton] at hrl
      subst hrl
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hg'
      rcases hg' with rfl | ⟨j, hj, rfl⟩
      · rw [face_lam]
        simp only [faceLam]
        show (if 0 < y then s.nv + fm s x else ft s) ≠ 0
        split_ifs <;> omega
      · have e1 : s.E.length + fm s x + 1 + j = s.E.length + fm s x + 1 + j := rfl
        rw [face_mR s x y hj]
        show (if j + 1 < y then s.nv + fm s x + j + 1 else ft s) ≠ 0
        split_ifs <;> omega
  · have hl : 0 < s.E.length := h.e0.1
    refine ⟨by rw [face_len]; omega, ?_, ?_⟩
    · rw [hold 0 hl]; exact h.e0.2.1
    · rw [hold 0 hl]; exact h.e0.2.2

theorem rootInv_stageN (ζ : ℕ → Step) : ∀ k, RootInv (stageN ζ k) := by
  intro k
  induction k with
  | zero => exact RootInv.init
  | succ k ih =>
    rw [stageN_succ413]
    cases hz : ζ k with
    | east => exact RootInv.stepEast (good_stageN ζ k) ih
    | face x y => exact RootInv.stepFace (good_stageN ζ k) ih x y

theorem bd_head_ne_zero {s : KState} (hg : Good s) {e : ℕ} (he : e < s.E.length)
    (hp : (s.edge e).missing = false) : (s.edge e).head ≠ 0 := by
  intro h0
  exact hg.inv.src_pres e he hp (by rw [h0]; exact hg.inv.zero_ss)

theorem bd_lr_tail_zero {s : KState} (hg : Good s) (hR : RootInv s) {a : ℕ} (ha : a ∈ s.LR)
    (h : (s.edge a).tail = 0) : a = 0 := by
  have hw := hg.inv.wf
  obtain ⟨a0, t1, t2, b, -, -, -, hLR⟩ := hg.geo.ex
  have key : ∀ i (hi : i < s.LR.length), (s.edge s.LR[i]).tail = 0 → i = 0 := by
    intro i hi ht
    by_contra hne
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hc := FW.chain_succ hLR i' hi
    have hlt : s.LR[i'] < s.E.length := hw.lt _ (by simp [List.getElem_mem])
    exact bd_head_ne_zero hg hlt (hw.lr _ (List.getElem_mem _)) (by rw [hc]; exact ht)
  obtain ⟨j, hj, hj0⟩ := List.mem_iff_getElem.1 hR.lr0
  have hj' : j = 0 := key j hj (by rw [hj0]; exact hR.e0.2.2)
  subst hj'
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 ha
  have := key i hi (by rw [hia]; exact h)
  subst this
  omega

/-- Shape of the right neighbour of a non-zero present out-dart at the vertex `0`. -/
theorem bd_zero_data {s : KState} (hg : Good s) (hR : RootInv s) {d : ℕ}
    (hd : d < 2 * s.E.length) (hpf : s.presentFwd d = true) (hvt : s.vt d = 0) (hne : d ≠ 0) :
    (d ^^^ 1) ∉ s.outerCycle ∧ ∃ y, s.rightNb d = some y ∧ y < 2 * s.E.length ∧
      s.presentFwd y = true ∧ y ≠ d := by
  have hw := hg.inv.wf
  obtain ⟨hev, hpr⟩ := (presentFwd_iff hd).1 hpf
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  have hdd : d = 2 * (d / 2) := by omega
  have hf0 : (s.edge (d / 2)).tail = 0 := by
    have : s.vt d = (s.edge (d / 2)).tail := by unfold KState.vt; rw [if_pos hev]
    rw [← this]; exact hvt
  have hfne : d / 2 ≠ 0 := by omega
  -- (i) the reverse dart is not on the outer cycle
  have hno : (d ^^^ 1) ∉ s.outerCycle := by
    intro ho
    rcases mem_outerCycle_iff.1 ho with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ | ⟨a, ha', ha⟩ | ⟨a, ha', ha⟩
    · rw [hdd, xor1_even] at ha; omega
    · rw [hdd, xor1_even] at ha; omega
    · rw [hdd, xor1_even] at ha
      have : a = d / 2 := by omega
      subst this
      exact hfne (bd_lr_tail_zero hg hR ha' hf0)
    · rw [hdd, xor1_even] at ha
      have : a = d / 2 := by omega
      subst this
      have := hw.ll _ ha'
      rw [hpr] at this; exact absurd this (by simp)
  -- (ii) the right neighbour
  have h1 := phi?_eq hg ⟨d ^^^ 1, hd1⟩
  set y := (phiOf hg ⟨d ^^^ 1, hd1⟩).1 with hy
  have hylt : y < 2 * s.E.length := (phiOf hg ⟨d ^^^ 1, hd1⟩).2
  have hrn : s.rightNb d = some y := by unfold KState.rightNb; exact h1
  have hvy : s.vt y = 0 := by
    rw [hy, Good.vt_phi hg ⟨d ^^^ 1, hd1⟩]
    have := vt_xor1 s (d ^^^ 1)
    rw [xor1_xor1] at this
    rw [← hvt, this]
  obtain ⟨rl, hrl, hdc⟩ := Emb.face_dart hg hd1 hno
  have hcyc : faceCycle rl ∈ s.cycles := by
    simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have hymem : y ∈ faceCycle rl := by
    rw [hy]; exact CycPart.phiPerm_mem hg.perm hcyc ⟨d ^^^ 1, hd1⟩ hdc
  have hpfy : s.presentFwd y = true := by
    unfold faceCycle at hymem
    rcases List.mem_append.1 hymem with hm | hm
    · obtain ⟨g, hgm, hgy⟩ := List.mem_map.1 hm
      have hyev : y % 2 = 0 := by omega
      rw [presentFwd_iff hylt]
      refine ⟨hyev, ?_⟩
      by_contra hmiss
      have hmt : (s.edge (y / 2)).missing = true := by simpa using hmiss
      have htl : (s.edge (y / 2)).tail = 0 := by
        have : s.vt y = (s.edge (y / 2)).tail := by unfold KState.vt; rw [if_pos hyev]
        rw [← this]; exact hvy
      exact hR.miss0 (y / 2) (by omega) hmt htl
    · exfalso
      obtain ⟨g, hgm, hgy⟩ := List.mem_map.1 hm
      have hgm' : g ∈ rl.2 := List.mem_reverse.1 hgm
      have hyodd : y % 2 = 1 := by omega
      have : s.vt y = (s.edge (y / 2)).head := by
        unfold KState.vt; rw [if_neg (by omega)]
      have hg' : y / 2 = g := by omega
      exact hR.head0 rl hrl g hgm' (by rw [← hg', ← this]; exact hvy)
  have hyd : y ≠ d := by
    intro hyd
    have hl := leftNb_of_phi hg hd1 (show s.phi? (d ^^^ 1) = some d from by have h1' := h1; rw [hyd] at h1'; exact h1')
    rw [xor1_xor1] at hl
    have e1 := leftNb_eq_rot hg ⟨d, hd⟩
    rw [hl] at e1
    have hfix : (kmapCM s hg).rot ⟨d, hd⟩ = ⟨d, hd⟩ := Fin.ext (Option.some.inj e1).symm
    have h0lt : 0 < 2 * s.E.length := by have := hR.e0.1; omega
    have hv0 : s.vt 0 = 0 := by
      unfold KState.vt; rw [if_pos (by norm_num)]; exact hR.e0.2.2
    have hsame := (Good.vt_eq_iff hg (x := ⟨d, hd⟩) (y := ⟨0, h0lt⟩)).1 (by rw [hvt]; exact hv0.symm)
    obtain ⟨k, hk⟩ := hsame.exists_pow_eq'
    have := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix k
    rw [this] at hk
    exact hne (by have h := congrArg Fin.val hk.2; simpa using h)
  exact ⟨hno, y, hrn, hylt, hpfy, hyd⟩

/-- The non-zero present out-darts at the vertex `0` are not rightmost. -/
theorem bd_notRightOut_zero {s : KState} (hg : Good s) (hR : RootInv s) {d : ℕ}
    (hd : d < 2 * s.E.length) (hpf : s.presentFwd d = true) (hvt : s.vt d = 0) (hne : d ≠ 0) :
    s.isRightOut d = false := by
  obtain ⟨hno, y, hrn, hylt, hpfy, hyd⟩ := bd_zero_data hg hR hd hpf hvt hne
  unfold KState.isRightOut
  rw [hrn]
  simp [hpf, hno, hpfy, hyd]

theorem rightOut_stage_zero (ζ : ℕ → Step) (K : ℕ) : (stageN ζ K).rightOut 0 = some 0 := by
  have hg := good_stageN ζ K
  have hR := rootInv_stageN ζ K
  have h0lt : 0 < 2 * (stageN ζ K).E.length := by have := hR.e0.1; omega
  have hpf0 : (stageN ζ K).presentFwd 0 = true := by
    rw [presentFwd_iff h0lt]; exact ⟨by norm_num, hR.e0.2.1⟩
  have hv0 : (stageN ζ K).vt 0 = 0 := by
    unfold KState.vt; rw [if_pos (by norm_num)]; exact hR.e0.2.2
  have hr0 : (stageN ζ K).isRightOut 0 = true := by
    have h1 : (1 : ℕ) ∈ (stageN ζ K).outerCycle :=
      mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inl ⟨0, hR.lr0, by norm_num⟩)))
    unfold KState.isRightOut
    rw [hpf0]
    have : (0 ^^^ 1 : ℕ) = 1 := by decide
    rw [this]
    simp [h1]
  unfold KState.rightOut
  have hfil : ((stageN ζ K).outDarts 0).filter (stageN ζ K).isRightOut = [0] := by
    have hnd := (outDarts_nodup (stageN ζ K) 0).filter (stageN ζ K).isRightOut
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 ?_)
    intro x
    simp only [List.mem_singleton]
    constructor
    · intro hx
      rw [List.mem_filter] at hx
      obtain ⟨hxo, hxr⟩ := hx
      obtain ⟨hxlt, hxpf, hxvt⟩ := mem_outDarts.mp hxo
      by_contra hne
      have := bd_notRightOut_zero hg hR hxlt hxpf hxvt hne
      rw [this] at hxr; exact absurd hxr (by simp)
    · rintro rfl
      rw [List.mem_filter]
      exact ⟨mem_outDarts.mpr ⟨h0lt, hpf0, hv0⟩, hr0⟩
  rw [hfil]

/-- **G.** The rightmost out-edge at the source vertex of any half-plane map is `λ_0`. -/
theorem rightOutHalf_root (ζ : ℕ → Step) :
    rightOutHalf ζ (endId ζ 0 false) = some (lamId ζ 0) := by
  have h0 : endId ζ 0 false = 0 := BipolarBusemann.Internal.Quadrant.endId_zero_false ζ
  have h1 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
  rw [h0, h1]
  unfold rightOutHalf
  apply BipolarBusemann.Internal.Quadrant.evLim_eq_some
  exact Filter.Eventually.of_forall fun K => rightOut_stage_zero ζ K

end BipolarBusemann.Internal.Section4

end
