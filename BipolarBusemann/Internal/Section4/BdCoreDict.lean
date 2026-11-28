module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreRight
public import BipolarBusemann.Internal.Section4.Lemma413Rot

/-!
# N2, stage level (packet BD-CORE): selectors of a restriction

For a dictionary `DictB s ŝ D ι ν` (`ŝ` is the restriction of `s` to the edges in `D`), the leftmost
out-dart of a vertex `vh` of `ŝ` is the preimage of the leftmost out-dart of `ν vh` in `s`, provided every
present out-dart of `s` at `ν vh` has its edge in `D` (`bd_dict_leftOut`).  The proof compares `isLeftOut` on the
two sides: from `s` to `ŝ` through the recorded faces (`bd_dict_isLeftOut_of`), and from `ŝ` to `s` through the
first return of the rotation (`StageMatch.rot`) and the lower-right list (`bd_dict_isLeftOut_to`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

theorem bd_dict_lt {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (h : DictB s ŝ D ι ν) {d : ℕ}
    (hd : d < 2 * ŝ.E.length) : dPhi ι d < 2 * s.E.length := by
  have := (h.rng (d / 2) (by omega)).1
  unfold dPhi; omega

theorem bd_dict_pf {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (h : DictB s ŝ D ι ν) {d : ℕ}
    (hd : d < 2 * ŝ.E.length) : s.presentFwd (dPhi ι d) = ŝ.presentFwd d := by
  have hlt := bd_dict_lt h hd
  have hflag : (s.edge (ι (d / 2))).missing = (ŝ.edge (d / 2)).missing := by
    rw [h.erec (d / 2) (by omega)]
  cases hs' : ŝ.presentFwd d
  · cases hs : s.presentFwd (dPhi ι d)
    · rfl
    · exfalso
      have h1 := (presentFwd_iff hlt).1 hs
      rw [dPhi_mod, dPhi_div, hflag] at h1
      have := (presentFwd_iff hd).2 h1
      rw [hs'] at this; exact absurd this (by simp)
  · have h1 := (presentFwd_iff hd).1 hs'
    have : s.presentFwd (dPhi ι d) = true := by
      rw [presentFwd_iff hlt, dPhi_mod, dPhi_div, hflag]; exact h1
    exact this

theorem bd_dict_inj {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (h : DictB s ŝ D ι ν) {x y : ℕ}
    (hx : x < 2 * ŝ.E.length) (hy : y < 2 * ŝ.E.length) (hxy : dPhi ι x = dPhi ι y) : x = y := by
  have h1 := dPhi_mod ι x
  have h2 := dPhi_mod ι y
  have h3 := dPhi_div ι x
  have h4 := dPhi_div ι y
  rw [hxy] at h1 h3
  have := h.inj (x / 2) (y / 2) (by omega) (by omega) (by rw [← h3, ← h4])
  omega

theorem bd_phi_outer_inv {s : KState} (hs : Good s) {x d : ℕ} (hx : x < 2 * s.E.length)
    (hd : d ∈ s.outerCycle) (h : s.phi? x = some d) : x ∈ s.outerCycle := by
  by_contra hno
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs hx hno
  have hcyc : faceCycle rl ∈ s.cycles := by
    simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have h1 := phi?_eq hs ⟨x, hx⟩
  rw [h] at h1
  have : d = (phiOf hs ⟨x, hx⟩).1 := Option.some.inj h1
  have hmem : d ∈ faceCycle rl := by
    rw [this]; exact CycPart.phiPerm_mem hs.perm hcyc ⟨x, hx⟩ hdl
  exact outer_disjoint_face hs hrl hmem hd

/-- The left neighbour of a dart off the outer cycle of `ŝ`. -/
theorem bd_dict_leftNb {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length) (hno : d ∉ ŝ.outerCycle) :
    s.leftNb (dPhi ι d) = (ŝ.leftNb d).map (dPhi ι) ∧ dPhi ι d ∉ s.outerCycle := by
  obtain ⟨rl, hrl, hdc⟩ := Emb.face_dart hŝ hd hno
  have hndŝ := KState.rl_nodup hŝ.inv
  have hnds := KState.rl_nodup hs.inv
  have hcŝ : KState.faceCycle rl ∈ ŝ.cycles := KState.faceCycle_mem_cycles hrl
  have hcs : (KState.faceCycle rl).map (dPhi ι) ∈ s.cycles := by
    rw [← faceCycle_map]
    exact KState.faceCycle_mem_cycles (h.faces rl hrl)
  have hcnd : ((KState.faceCycle rl).map (dPhi ι)).Nodup :=
    (List.nodup_flatten.mp hnds).1 _ hcs
  have h1 : ŝ.phiInv? d = some (CycPart.prv (KState.faceCycle rl) d) :=
    KState.phiInv?_of_mem hndŝ hcŝ hdc
  have h2 : s.phiInv? (dPhi ι d) = some (dPhi ι (CycPart.prv (KState.faceCycle rl) d)) := by
    rw [KState.phiInv?_of_mem hnds hcs (List.mem_map.mpr ⟨_, hdc, rfl⟩),
      CycPart.prv_map hcnd hdc]
  refine ⟨?_, ?_⟩
  · unfold KState.leftNb
    rw [h1, h2]
    simp only [Option.map_some, dPhi_xor]
  · have hfm : (rl.1.map ι, rl.2.map ι) ∈ s.faces := h.faces rl hrl
    have : dPhi ι d ∈ KState.faceCycle (rl.1.map ι, rl.2.map ι) := by
      rw [faceCycle_map]; exact List.mem_map.mpr ⟨_, hdc, rfl⟩
    exact outer_disjoint_face hs hfm this

/-- From `s` to `ŝ`. -/
theorem bd_dict_isLeftOut_of {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length)
    (hL : s.isLeftOut (dPhi ι d) = true) : ŝ.isLeftOut d = true := by
  have hlt := bd_dict_lt h hd
  have hpD : s.presentFwd (dPhi ι d) = true := by
    unfold KState.isLeftOut at hL
    simpa using (Bool.and_eq_true_iff.1 hL).1
  have hpf : ŝ.presentFwd d = true := by rw [← bd_dict_pf h hd]; exact hpD
  by_cases hout : d ∈ ŝ.outerCycle
  · simp [KState.isLeftOut, hpf, hout]
  · obtain ⟨hln, hnoS⟩ := bd_dict_leftNb hs hŝ h hd hout
    obtain ⟨z, hz⟩ : ∃ z, ŝ.leftNb d = some z := ⟨_, leftNb_eq_rot hŝ ⟨d, hd⟩⟩
    have hzlt := leftNb_lt hŝ hd hz
    rw [hz] at hln
    simp only [Option.map_some] at hln
    unfold KState.isLeftOut at hL ⊢
    rw [hln] at hL
    rw [hz]
    simp only [hpD, hpf, Bool.true_and, decide_eq_false hnoS, decide_eq_false hout,
      Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hL ⊢
    rcases hL with h1 | h1
    · exact Or.inl (bd_dict_inj h hzlt hd h1)
    · right; rw [← bd_dict_pf h hzlt]; exact h1

/-- From `ŝ` to `s`, for a dart at a vertex all of whose present out-darts lie in `D`. -/
theorem bd_dict_isLeftOut_to {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {d : ℕ} (hd : d < 2 * ŝ.E.length)
    (hcl : ∀ x, x < 2 * s.E.length → s.vt x = s.vt (dPhi ι d) → s.presentFwd x = true → x / 2 ∈ D)
    (hL : ŝ.isLeftOut d = true) : s.isLeftOut (dPhi ι d) = true := by
  have hlt := bd_dict_lt h hd
  have hpf : ŝ.presentFwd d = true := by
    unfold KState.isLeftOut at hL
    simpa using (Bool.and_eq_true_iff.1 hL).1
  have hpD : s.presentFwd (dPhi ι d) = true := by rw [bd_dict_pf h hd]; exact hpf
  have sm := stageMatch_of_dict hs hŝ h
  obtain ⟨z, hz⟩ : ∃ z, ŝ.leftNb d = some z := ⟨_, leftNb_eq_rot hŝ ⟨d, hd⟩⟩
  have hzlt := leftNb_lt hŝ hd hz
  obtain ⟨m, hm0, hmeq, hmin⟩ := sm.rot d z hd hz
  by_cases hm1 : m = 1
  · subst hm1
    have hy : s.leftNb (dPhi ι d) = some (dPhi ι z) := by simpa [KState.rotIter?] using hmeq
    have hL' := hL
    unfold KState.isLeftOut at hL' ⊢
    rw [hz] at hL'
    rw [hy]
    simp only [hpD, hpf, Bool.true_and, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at hL' ⊢
    rcases hL' with h1 | h1 | h1
    · -- the corner is external in `ŝ`
      by_cases hzd : z = d
      · right; left; rw [hzd]
      by_cases hzp : ŝ.presentFwd z = true
      · -- the right neighbour of `z` is `d`; the dart `z ^^^ 1` is on the outer cycle
        obtain ⟨hz1lt, hphi⟩ := phi_of_leftNb hŝ hd hz
        have hz1 : (z ^^^ 1) ∈ ŝ.outerCycle := bd_phi_outer_inv hŝ hz1lt h1 hphi
        have hzev : z % 2 = 0 := ((presentFwd_iff hzlt).1 hzp).1
        have hlr : z / 2 ∈ ŝ.LR := by
          rcases mem_outerCycle_iff.1 hz1 with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ | ⟨a, ha', ha⟩ | ⟨a, ha', _⟩
          · rcases Nat.even_or_odd' z with ⟨k, rfl | rfl⟩
            · rw [xor1_even] at ha; omega
            · omega
          · rcases Nat.even_or_odd' z with ⟨k, rfl | rfl⟩
            · rw [xor1_even] at ha; omega
            · omega
          · rcases Nat.even_or_odd' z with ⟨k, rfl | rfl⟩
            · rw [xor1_even] at ha
              have : a = k := by omega
              subst this
              simpa using ha'
            · omega
          · rw [h.LL] at ha'; simp at ha'
        have hslr : ι (z / 2) ∈ s.LR := by rw [h.LR]; exact List.mem_map.mpr ⟨_, hlr, rfl⟩
        have hy1 : (dPhi ι z ^^^ 1) ∈ s.outerCycle := by
          refine mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inl ⟨ι (z / 2), hslr, ?_⟩)))
          have hzz : z = 2 * (z / 2) := by omega
          rw [hzz, dPhi_even, xor1_even, ← hzz]
        obtain ⟨-, hphiS⟩ := phi_of_leftNb hs hlt hy
        exact Or.inl (bd_phi_outer hs hy1 hphiS)
      · right; right
        have : ŝ.presentFwd z = false := by simpa using hzp
        rw [← bd_dict_pf h hzlt] at this
        simpa using this
    · right; left; rw [h1]
    · right; right; rw [bd_dict_pf h hzlt]; exact h1
  · -- the first neighbour is not an edge of the restriction
    obtain ⟨y', hy'⟩ : ∃ y', s.leftNb (dPhi ι d) = some y' := ⟨_, leftNb_eq_rot hs ⟨_, hlt⟩⟩
    have hy'lt := leftNb_lt hs hlt hy'
    have hvt : s.vt y' = s.vt (dPhi ι d) := by
      have e1 := leftNb_eq_rot hs ⟨dPhi ι d, hlt⟩
      rw [hy'] at e1
      have e2 := rot_vt hs ⟨dPhi ι d, hlt⟩
      rw [Option.some.inj e1]; exact e2
    have hnD := hmin 1 Nat.one_pos (by omega) y' (by simp [KState.rotIter?, hy'])
    have hnp : s.presentFwd y' = false := by
      by_contra hc
      exact hnD ⟨hy'lt, hcl y' hy'lt hvt (by simpa using hc)⟩
    unfold KState.isLeftOut
    rw [hy']
    simp [hpD, hnp]

/-- **Stage-level N2.**  The leftmost out-edge of `ŝ` at `vh` is the preimage of the leftmost out-edge of `s`
at `ν vh`. -/
theorem bd_dict_leftOut {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : Good s) (hŝ : Good ŝ)
    (h : DictB s ŝ D ι ν) {vh : ℕ} (hvh : vh < ŝ.nv)
    (hcl : ∀ x, x < 2 * s.E.length → s.vt x = ν vh → s.presentFwd x = true → x / 2 ∈ D)
    {e1 : ℕ} (hleft : s.leftOut (ν vh) = some e1) :
    ∃ ê, ê < ŝ.E.length ∧ ι ê = e1 ∧ ŝ.leftOut vh = some ê := by
  obtain ⟨d1, hf, hd1e⟩ := leftOut_eq_some_dart hleft
  have hmem : d1 ∈ ((s.outDarts (ν vh)).filter s.isLeftOut) := by rw [hf]; simp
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
  have hl1 : ŝ.isLeftOut (2 * ê) = true := bd_dict_isLeftOut_of hs hŝ h hdhlt (by rw [hφ]; exact hleft1)
  refine ⟨ê, hê, hιê, ?_⟩
  unfold KState.leftOut
  have hfil : (ŝ.outDarts vh).filter ŝ.isLeftOut = [2 * ê] := by
    have hnd : ((ŝ.outDarts vh).filter ŝ.isLeftOut).Nodup := (outDarts_nodup _ vh).filter _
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
      have hxs := bd_dict_isLeftOut_to hs hŝ h hxlt hcl' hxl
      have hpx : s.presentFwd (dPhi ι x) = true := by rw [bd_dict_pf h hxlt]; exact hxpf
      have hxmem : dPhi ι x ∈ (s.outDarts (ν vh)).filter s.isLeftOut := by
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
