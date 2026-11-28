module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreDict
public import BipolarBusemann.Internal.Section4.BdCoreRight

/-!
# N2, stage level, right selector (packet BD-CORE, root closure)

The right-selector analogue of `BdCoreDict`: for `DictB s ŝ D ι ν`, `isRightOut` agrees on the two sides at a
vertex all of whose present out-darts of `s` lie in `D`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

/-- The right neighbour of a dart whose reverse is off the outer cycle of `ŝ`. -/
theorem bd_dict_rightNb {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length) (hno : (d ^^^ 1) ∉ ŝ.outerCycle) :
    s.rightNb (dPhi ι d) = (ŝ.rightNb d).map (dPhi ι) ∧ (dPhi ι d ^^^ 1) ∉ s.outerCycle := by
  have hd1 : d ^^^ 1 < 2 * ŝ.E.length := xor1_lt hd
  obtain ⟨rl, hrl, hdc⟩ := Emb.face_dart hŝ hd1 hno
  have hndŝ := KState.rl_nodup hŝ.inv
  have hnds := KState.rl_nodup hs.inv
  have hcŝ : KState.faceCycle rl ∈ ŝ.cycles := KState.faceCycle_mem_cycles hrl
  have hcs : (KState.faceCycle rl).map (dPhi ι) ∈ s.cycles := by
    rw [← faceCycle_map]
    exact KState.faceCycle_mem_cycles (h.faces rl hrl)
  have hcnd : ((KState.faceCycle rl).map (dPhi ι)).Nodup :=
    (List.nodup_flatten.mp hnds).1 _ hcs
  have h1 : ŝ.phi? (d ^^^ 1) = some (CycPart.nxt (KState.faceCycle rl) (d ^^^ 1)) := by
    show CycPart.succIn ŝ.cycles (d ^^^ 1) = _
    rw [CycPart.succIn_of_mem hndŝ hcŝ hdc]
  have hdc' : (dPhi ι d ^^^ 1) ∈ (KState.faceCycle rl).map (dPhi ι) := by
    rw [← dPhi_xor]; exact List.mem_map.mpr ⟨_, hdc, rfl⟩
  have h2 : s.phi? (dPhi ι d ^^^ 1) = some (dPhi ι (CycPart.nxt (KState.faceCycle rl) (d ^^^ 1))) := by
    show CycPart.succIn s.cycles _ = _
    rw [CycPart.succIn_of_mem hnds hcs hdc', ← dPhi_xor, CycPart.nxt_map hcnd hdc]
  refine ⟨?_, ?_⟩
  · unfold KState.rightNb
    rw [h1, h2]
    rfl
  · have hfm : (rl.1.map ι, rl.2.map ι) ∈ s.faces := h.faces rl hrl
    have : dPhi ι d ^^^ 1 ∈ KState.faceCycle (rl.1.map ι, rl.2.map ι) := by
      rw [faceCycle_map, ← dPhi_xor]; exact List.mem_map.mpr ⟨_, hdc, rfl⟩
    exact outer_disjoint_face hs hfm this


/-- From `s` to `ŝ`. -/
theorem bd_dict_isRightOut_of {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length)
    (hR : s.isRightOut (dPhi ι d) = true) : ŝ.isRightOut d = true := by
  have hlt := bd_dict_lt h hd
  have hpD : s.presentFwd (dPhi ι d) = true := by
    unfold KState.isRightOut at hR
    simpa using (Bool.and_eq_true_iff.1 hR).1
  have hpf : ŝ.presentFwd d = true := by rw [← bd_dict_pf h hd]; exact hpD
  by_cases hout : (d ^^^ 1) ∈ ŝ.outerCycle
  · simp [KState.isRightOut, hpf, hout]
  · obtain ⟨hrn, hnoS⟩ := bd_dict_rightNb hs hŝ h hd hout
    have h1 := phi?_eq hŝ ⟨d ^^^ 1, xor1_lt hd⟩
    set z := (phiOf hŝ ⟨d ^^^ 1, xor1_lt hd⟩).1 with hzdef
    have hzlt : z < 2 * ŝ.E.length := (phiOf hŝ ⟨d ^^^ 1, xor1_lt hd⟩).2
    have hz : ŝ.rightNb d = some z := by unfold KState.rightNb; exact h1
    rw [hz] at hrn
    simp only [Option.map_some] at hrn
    unfold KState.isRightOut at hR ⊢
    rw [hrn] at hR
    rw [hz]
    simp only [hpD, hpf, Bool.true_and, decide_eq_false hnoS, decide_eq_false hout,
      Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hR ⊢
    rcases hR with h1 | h1
    · exact Or.inl (bd_dict_inj h hzlt hd h1)
    · right; rw [← bd_dict_pf h hzlt]; exact h1

/-- From `ŝ` to `s`, for a dart at a vertex all of whose present out-darts lie in `D`. -/
theorem bd_dict_isRightOut_to {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length)
    (hcl : ∀ x, x < 2 * s.E.length → s.vt x = s.vt (dPhi ι d) → s.presentFwd x = true → x / 2 ∈ D)
    (hR : ŝ.isRightOut d = true) : s.isRightOut (dPhi ι d) = true := by
  have hlt := bd_dict_lt h hd
  have hpf : ŝ.presentFwd d = true := by
    unfold KState.isRightOut at hR
    simpa using (Bool.and_eq_true_iff.1 hR).1
  have hpD : s.presentFwd (dPhi ι d) = true := by rw [bd_dict_pf h hd]; exact hpf
  by_cases hout : (d ^^^ 1) ∈ ŝ.outerCycle
  · have hev : d % 2 = 0 := ((presentFwd_iff hd).1 hpf).1
    have hlr : d / 2 ∈ ŝ.LR := by
      rcases mem_outerCycle_iff.1 hout with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ | ⟨a, ha', ha⟩ | ⟨a, ha', _⟩
      · rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
        · rw [xor1_even] at ha; omega
        · omega
      · rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
        · rw [xor1_even] at ha; omega
        · omega
      · rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
        · rw [xor1_even] at ha
          have : a = k := by omega
          subst this
          simpa using ha'
        · omega
      · rw [h.LL] at ha'; simp at ha'
    have hslr : ι (d / 2) ∈ s.LR := by rw [h.LR]; exact List.mem_map.mpr ⟨_, hlr, rfl⟩
    have hy1 : (dPhi ι d ^^^ 1) ∈ s.outerCycle := by
      refine mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inl ⟨ι (d / 2), hslr, ?_⟩)))
      have hdd : d = 2 * (d / 2) := by omega
      rw [hdd, dPhi_even, xor1_even, ← hdd]
    simp [KState.isRightOut, hpD, hy1]
  · have sm := stageMatch_of_dict hs hŝ h
    have h1 := phi?_eq hŝ ⟨d ^^^ 1, xor1_lt hd⟩
    set w := (phiOf hŝ ⟨d ^^^ 1, xor1_lt hd⟩).1 with hwdef
    have hwlt : w < 2 * ŝ.E.length := (phiOf hŝ ⟨d ^^^ 1, xor1_lt hd⟩).2
    have hrw : ŝ.rightNb d = some w := by unfold KState.rightNb; exact h1
    have hlw : ŝ.leftNb w = some d := by
      have := leftNb_of_phi hŝ (xor1_lt hd) (show ŝ.phi? (d ^^^ 1) = some w from h1)
      rwa [xor1_xor1] at this
    obtain ⟨m, hm0, hmeq, hmin⟩ := sm.rot w d hwlt hlw
    by_cases hm1 : m = 1
    · subst hm1
      have hy : s.leftNb (dPhi ι w) = some (dPhi ι d) := by simpa [KState.rotIter?] using hmeq
      have hrD : s.rightNb (dPhi ι d) = some (dPhi ι w) :=
        bd_rightNb_of_leftNb hs (bd_dict_lt h hwlt) hy
      have hR' := hR
      unfold KState.isRightOut at hR' ⊢
      rw [hrw] at hR'
      rw [hrD]
      simp only [hpD, hpf, Bool.true_and, decide_eq_false hout, Bool.false_or, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at hR' ⊢
      right
      rcases hR' with h1 | h1
      · left; rw [h1]
      · right; rw [bd_dict_pf h hwlt]; exact h1
    · obtain ⟨y', hy', hly'⟩ : ∃ y', s.rotIter? (m - 1) (dPhi ι w) = some y' ∧
          s.leftNb y' = some (dPhi ι d) := by
        have hm' : m = (m - 1) + 1 := by omega
        rw [hm'] at hmeq
        simp only [KState.rotIter?] at hmeq
        obtain ⟨y', hy', hl⟩ := Option.bind_eq_some_iff.mp hmeq
        exact ⟨y', hy', hl⟩
      have hy'lt : y' < 2 * s.E.length := bd_leftNb_dom hs hly'
      have hrD := bd_rightNb_of_leftNb hs hy'lt hly'
      have hvt : s.vt y' = s.vt (dPhi ι d) := by
        have e1 := leftNb_eq_rot hs ⟨y', hy'lt⟩
        rw [hly'] at e1
        have e2 := rot_vt hs ⟨y', hy'lt⟩
        rw [← Option.some.inj e1] at e2
        exact e2.symm
      have hnD := hmin (m - 1) (by omega) (by omega) y' hy'
      have hnp : s.presentFwd y' = false := by
        by_contra hc
        exact hnD ⟨hy'lt, hcl y' hy'lt hvt (by simpa using hc)⟩
      unfold KState.isRightOut
      rw [hrD]
      simp [hpD, hnp]

/-- **Stage-level N2.**  The rightmost out-edge of `ŝ` at `vh` is the preimage of the rightmost out-edge of `s`
at `ν vh`. -/
theorem bd_dict_rightOut {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {vh : ℕ} (hvh : vh < ŝ.nv)
    (hcl : ∀ x, x < 2 * s.E.length → s.vt x = ν vh → s.presentFwd x = true → x / 2 ∈ D)
    {e1 : ℕ} (hleft : s.rightOut (ν vh) = some e1) :
    ∃ ê, ê < ŝ.E.length ∧ ι ê = e1 ∧ ŝ.rightOut vh = some ê := by
  obtain ⟨d1, hf, hd1e⟩ := rightOut_eq_some_dart' hleft
  have hmem : d1 ∈ ((s.outDarts (ν vh)).filter s.isRightOut) := by rw [hf]; simp
  rw [List.mem_filter] at hmem
  obtain ⟨hout, hleft1⟩ := hmem
  obtain ⟨hd1lt, hd1pf, hd1vt⟩ := mem_outDarts.mp hout
  have hd1ev : d1 % 2 = 0 := ((presentFwd_iff hd1lt).1 hd1pf).1
  have hD : e1 ∈ D := by rw [← hd1e]; exact hcl d1 hd1lt hd1vt hd1pf
  obtain ⟨ê, hê, hιê⟩ := h.surj e1 (by omega) hD
  have hdhlt : 2 * ê < 2 * ŝ.E.length := by omega
  have hφ : dPhi ι (2 * ê) = d1 := by rw [dPhi_even, hιê]; omega
  have hvt : ŝ.vt (2 * ê) = vh := by
    have h1 := DictB.vt h hdhlt
    rw [hφ, hd1vt] at h1
    exact h.νinj _ _ (vt_lt_nv hŝ hdhlt) hvh h1.symm
  have hpf : ŝ.presentFwd (2 * ê) = true := by rw [← bd_dict_pf h hdhlt, hφ]; exact hd1pf
  have hl1 : ŝ.isRightOut (2 * ê) = true := bd_dict_isRightOut_of hs hŝ h hdhlt (by rw [hφ]; exact hleft1)
  refine ⟨ê, hê, hιê, ?_⟩
  unfold KState.rightOut
  have hfil : (ŝ.outDarts vh).filter ŝ.isRightOut = [2 * ê] := by
    have hnd : ((ŝ.outDarts vh).filter ŝ.isRightOut).Nodup := (outDarts_nodup _ vh).filter _
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 ?_)
    intro x
    simp only [List.mem_singleton]
    constructor
    swap
    · rintro rfl
      rw [List.mem_filter]; exact ⟨mem_outDarts.mpr ⟨hdhlt, hpf, hvt⟩, hl1⟩
    · intro hx
      rw [List.mem_filter] at hx
      obtain ⟨hxo, hxl⟩ := hx
      obtain ⟨hxlt, hxpf, hxvt⟩ := mem_outDarts.mp hxo
      have hvx : s.vt (dPhi ι x) = s.vt (dPhi ι (2 * ê)) := by
        rw [DictB.vt h hxlt, DictB.vt h hdhlt, hxvt, hvt]
      have hcl' : ∀ y, y < 2 * s.E.length → s.vt y = s.vt (dPhi ι x) → s.presentFwd y = true →
          y / 2 ∈ D := by
        intro y hy hvy hpy
        refine hcl y hy ?_ hpy
        rw [hvy, DictB.vt h hxlt, hxvt]
      have hxs := bd_dict_isRightOut_to hs hŝ h hxlt hcl' hxl
      have hpx : s.presentFwd (dPhi ι x) = true := by rw [bd_dict_pf h hxlt]; exact hxpf
      have hxmem : dPhi ι x ∈ (s.outDarts (ν vh)).filter s.isRightOut := by
        rw [List.mem_filter]
        refine ⟨mem_outDarts.mpr ⟨bd_dict_lt h hxlt, hpx, ?_⟩, hxs⟩
        rw [DictB.vt h hxlt, hxvt]
      rw [hf] at hxmem
      simp only [List.mem_singleton] at hxmem
      exact bd_dict_inj h hxlt hdhlt (by rw [hxmem, hφ])
  rw [hfil]
  simp only
  congr 1
  omega

end BipolarBusemann.Internal.Section4

end
