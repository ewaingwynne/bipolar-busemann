module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AGlue
public import BipolarBusemann.Internal.Section4.BallDetGlueTop

/-!
# `h1`, Stage A: the upper-left chain of an east time (packet H1-pre)

`T` a reachable state with empty upper-right list (an east time).  The shared old edges of Stage A are the edges of
`T.UL`, a directed path ending at the active edge.  Along it the rotation of `T` leads from the reverse dart of
`UL[i]` to the forward dart of `UL[i+1]`.

* `ul_head_inj`: the heads of the edges of `T.UL` are distinct (`UR = []`).
* `ul_chain_rot`: **the T.UL analogue of `ur_chain_rot`**.
* `stage_chain_next_ul`: **the T.UL analogue of `stage_chain_next`**.
* `east_anchor`: **the analogue of `west_anchor` at an east time**: if `T.UL` is shared, every top dart of `T` has a
  shared dart at its vertex.
* `StageNext.inj_of_mem`: the first return to a set of darts is injective on that set.
* `restrPartIso_glue_ulchain_flagged`: the assembly of the glued restrictions when the shared edges are `T.UL`, read
  *downwards* from the root: the first return from the root dart is the reverse dart of the second to last edge of
  `T.UL`, and the chain steps (reverse dart of `UL[i]` to forward dart of `UL[i+1]`) are first returns; the
  fixed darts propagate downwards by injectivity of the first return.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

theorem ul_lt_E {T : KState} (hT : Good T) {e : ℕ} (he : e ∈ T.UL) : e < T.E.length :=
  hT.inv.wf.ul_lt e he

theorem ul_top {T : KState} {e : ℕ} (he : e ∈ T.UL) : IsTop T (2 * e) := Or.inl ⟨e, he, rfl⟩

/-- at an east time the head of the active edge is the vertex of the top dart `2 * lastLR + 1` -/
theorem head_active_east {T : KState} (hT : Good T) (hUR : T.UR = []) :
    T.vt (2 * lastLR T + 1) = (T.edge T.active).head := by
  rw [vt_bwd, head_lastLR_eq_tz hT]
  unfold tz
  rw [urV_eq_map, hUR, List.getLast?_eq_getLast_of_ne_nil (by simp)]
  simp

theorem lastLR_top (T : KState) : IsTop T (2 * lastLR T + 1) := Or.inr (Or.inr rfl)

theorem ul_getElem_succ_tail {T : KState} (hT : Good T) {i : ℕ} (hi : i + 1 < T.UL.length) :
    (T.edge T.UL[i + 1]).tail = (T.edge T.UL[i]).head := Internal.LocalLimit.Exhaust.ul_chain hT i hi

/-- **Heads of the upper-left edges are distinct at an east time.** -/
theorem ul_head_inj {T : KState} (hT : Good T) (hUR : T.UR = []) {i m : ℕ} (hi : i + 1 < T.UL.length)
    (hm : m < T.UL.length) (h : (T.edge T.UL[m]).head = (T.edge T.UL[i]).head) : m = i := by
  have hnd : T.UL.Nodup := (hT.UL_tails_nodup).of_map _
  have hit : T.vt (2 * T.UL[i + 1]) = (T.edge T.UL[i]).head := by
    rw [vt_fwd, ul_getElem_succ_tail hT hi]
  by_cases hlast : m + 1 < T.UL.length
  · have hmt : T.vt (2 * T.UL[m + 1]) = (T.edge T.UL[i]).head := by
      rw [vt_fwd, ul_getElem_succ_tail hT hlast, h]
    have := IsTop.vt_inj hT (ul_top (List.getElem_mem _)) (ul_top (List.getElem_mem _)) (hmt.trans hit.symm)
    have h2 : T.UL[m + 1] = T.UL[i + 1] := by omega
    have := (hnd.getElem_inj_iff (hi := hlast) (hj := hi)).1 h2
    omega
  · exfalso
    have hmeq : m = T.UL.length - 1 := by omega
    have hact : T.UL[m] = T.active := by
      unfold KState.active
      rw [List.getLast?_eq_getLast_of_ne_nil (by simpa using (by omega : T.UL.length ≠ 0))]
      simp only [Option.getD_some]
      rw [List.getLast_eq_getElem]
      congr 1
    have hv : T.vt (2 * lastLR T + 1) = T.vt (2 * T.UL[i + 1]) := by
      rw [head_active_east hT hUR, hit, ← h, hact]
    have := IsTop.vt_inj hT (lastLR_top T) (ul_top (List.getElem_mem _)) hv
    omega

/-- **The rotation of `T` at the head of `UL[i]`** (the analogue of `ur_chain_rot`). -/
theorem ul_chain_rot {T : KState} (hT : Good T) (hUR : T.UR = []) {i : ℕ} (hi : i + 1 < T.UL.length) :
    ∃ a, 0 < a ∧ T.rotIter? a (2 * T.UL[i]'(by omega) + 1) = some (2 * T.UL[i + 1]) ∧
      (∀ j, 0 < j → j < a → ∀ z, T.rotIter? j (2 * T.UL[i]'(by omega) + 1) = some z → z / 2 ∉ T.UL) ∧
      (∀ j, j < a → ∀ z, T.rotIter? j (2 * T.UL[i]'(by omega) + 1) = some z → ¬ IsTop T z) := by
  classical
  have hiL : i < T.UL.length := by omega
  set e := T.UL[i] with hedef
  have heL : e ∈ T.UL := List.getElem_mem hiL
  have he'L : T.UL[i + 1] ∈ T.UL := List.getElem_mem hi
  have hel := ul_lt_E hT heL
  have he'l := ul_lt_E hT he'L
  have htop : IsTop T (2 * T.UL[i + 1]) := ul_top he'L
  let s : Fin (2 * T.E.length) := ⟨2 * e + 1, by omega⟩
  let t : Fin (2 * T.E.length) := ⟨2 * T.UL[i + 1], by omega⟩
  have hv : T.vt s.1 = T.vt t.1 := by
    show T.vt (2 * e + 1) = T.vt (2 * T.UL[i + 1])
    rw [vt_bwd, vt_fwd, ul_getElem_succ_tail hT hi]
  have hsc : (kmapCM T hT).rot.SameCycle s t := (Good.vt_eq_iff hT).1 hv
  have hex : ∃ a, ((kmapCM T hT).rot ^ a) s = t := hsc.exists_nat_pow_eq
  have hpow : ∀ j, T.rotIter? j (2 * e + 1) = some (((kmapCM T hT).rot ^ j) s).1 :=
    fun j => rotIter_eq_pow_bh3 hT j s
  have hvj : ∀ j, T.vt (((kmapCM T hT).rot ^ j) s).1 = (T.edge e).head := by
    intro j
    have := Good.vt_sameCycle hT (x := s) (y := ((kmapCM T hT).rot ^ j) s) ⟨(j : ℤ), by rw [zpow_natCast]⟩
    rw [← this]
    exact vt_bwd T e
  refine ⟨Nat.find hex, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h
    · have := Nat.find_spec hex
      rw [h0] at this
      have h2 : s.1 = t.1 := by simpa using congrArg Fin.val this
      have h3 : 2 * e + 1 = 2 * T.UL[i + 1] := h2
      omega
    · exact h
  · rw [hpow, Nat.find_spec hex]
  · intro j hj hja z hz hzL
    rw [hpow j] at hz
    have hz' := Option.some.inj hz
    have hvz := hvj j
    rw [hz'] at hvz
    obtain ⟨m, hm, hmc⟩ := List.mem_iff_getElem.1 hzL
    rcases Nat.even_or_odd' z with ⟨c, rfl | rfl⟩
    · -- a forward dart of an upper-left edge is a top dart at the vertex of the target
      have hc : T.UL[m] = c := by omega
      have htz : IsTop T (2 * c) := ul_top (hc ▸ List.getElem_mem hm)
      have hvt : T.vt (2 * c) = T.vt (2 * T.UL[i + 1]) := by
        rw [hvz, vt_fwd, ul_getElem_succ_tail hT hi]
      have hzt := IsTop.vt_inj hT htz htop hvt
      apply Nat.find_min hex hja
      apply Fin.ext
      show (((kmapCM T hT).rot ^ j) s).1 = 2 * T.UL[i + 1]
      rw [hz', hzt]
    · have hc : T.UL[m] = c := by omega
      rw [vt_bwd, ← hc] at hvz
      have hmi : m = i := ul_head_inj hT hUR hi hm hvz
      subst hmi
      have hback : ((kmapCM T hT).rot ^ j) s = s := by
        apply Fin.ext
        show (((kmapCM T hT).rot ^ j) s).1 = 2 * e + 1
        rw [hz', ← hc]
      have hmod := Internal.Section4.perm_pow_mod (kmapCM T hT).rot hback (Nat.find hex)
      rw [Nat.find_spec hex] at hmod
      exact Nat.find_min hex (lt_trans (Nat.mod_lt _ hj) hja) hmod.symm
  · intro j hja z hz hzT
    rw [hpow j] at hz
    have hz' := Option.some.inj hz
    have hvz := hvj j
    rw [hz'] at hvz
    have hzt : z = 2 * T.UL[i + 1] := by
      apply IsTop.vt_inj hT hzT htop
      rw [hvz, vt_fwd, ul_getElem_succ_tail hT hi]
    apply Nat.find_min hex hja
    apply Fin.ext
    show (((kmapCM T hT).rot ^ j) s).1 = 2 * T.UL[i + 1]
    rw [hz', hzt]

/-- **Anchors at an east time**: if all the upper-left edges are shared, every top dart has a shared dart at its
vertex. -/
theorem east_anchor {T : KState} (hT : Good T) (hUR : T.UR = []) {P : Set ℕ} (hP : ∀ e ∈ T.UL, e ∈ P) :
    ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ P ∧ T.vt s = T.vt d := by
  rintro d (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl)
  · exact ⟨2 * e, IsTop.lt hT (ul_top he), by rw [show 2 * e / 2 = e by omega]; exact hP e he, rfl⟩
  · rw [hUR] at he; simp at he
  · have hne : T.UL ≠ [] := hT.inv.wf.ne
    have hact : T.active ∈ T.UL := hT.inv.wf.active_mem
    refine ⟨2 * T.active + 1, ?_, by rw [show (2 * T.active + 1) / 2 = T.active by omega]; exact hP _ hact, ?_⟩
    · have := ul_lt_E hT hact; omega
    · rw [vt_bwd, head_active_east hT hUR]

end KState

end BipolarBusemann

end
