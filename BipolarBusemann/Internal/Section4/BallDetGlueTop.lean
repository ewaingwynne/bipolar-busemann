module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueChain

/-!
# `BallDet`, clause 3: the old stage at its top boundary (packet BALLDET-F)

`T` a reachable state, `L = T.active :: T.UR` (the old active edge followed by the upper-right stubs: a directed
path, `urV T = L.map head`).

* `ur_chain_rot`: at the head of `L[i]`, the rotation of `T` leads from the reverse dart of `L[i]` to the forward
  dart of the next edge `T.UR[i]` through darts that are not top darts and are not darts of `L`.
* `stage_chain_next`: hence in every later stage `S` and for every piece `D` whose old edges are the edges of `L`,
  the first return of `S` to `D` from the reverse dart of `L[i]` is the forward dart of `L[i+1]` (the chain
  hypotheses `hch` of `restrPartIso_glue_chain`).
* `west_anchor`: if `T.UL = [T.active]` (a west time), every top dart of `T` has a dart of `L` at its vertex (the
  hypothesis `hanc`).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

theorem urV_eq_map (T : KState) : urV T = (T.active :: T.UR).map fun e => (T.edge e).head := rfl

theorem ur_tail_eq {T : KState} (hT : Good T) {i : ℕ} (hi : i < T.UR.length) :
    (T.edge T.UR[i]).tail = (T.edge ((T.active :: T.UR)[i]'(by simp; omega))).head := by
  have hc := hT.inv.ur_chain
  have h1 : (T.UR.map fun e => (T.edge e).tail)[i]? = some (T.edge T.UR[i]).tail := by
    simp [List.getElem?_eq_getElem hi]
  rw [hc, urV_eq_map] at h1
  have hlen : i < ((T.active :: T.UR).map fun e => (T.edge e).head).dropLast.length := by simp; omega
  rw [List.getElem?_eq_getElem hlen, List.getElem_dropLast, List.getElem_map] at h1
  exact (Option.some.inj h1).symm

theorem mem_L_lt {T : KState} (hT : Good T) {e : ℕ} (he : e ∈ T.active :: T.UR) : 2 * e < 2 * T.E.length := by
  apply IsTop.lt hT
  rcases List.mem_cons.1 he with rfl | h
  · exact Or.inl ⟨_, hT.inv.wf.active_mem, rfl⟩
  · exact Or.inr (Or.inl ⟨_, h, rfl⟩)

theorem L_head_inj {T : KState} (hT : Good T) {a b : ℕ} (ha : a < (T.active :: T.UR).length)
    (hb : b < (T.active :: T.UR).length)
    (h : (T.edge (T.active :: T.UR)[a]).head = (T.edge (T.active :: T.UR)[b]).head) : a = b := by
  have hnd := hT.inv.ur_nodup
  rw [urV_eq_map] at hnd
  have ha' : a < ((T.active :: T.UR).map fun e => (T.edge e).head).length := by simpa using ha
  have hb' : b < ((T.active :: T.UR).map fun e => (T.edge e).head).length := by simpa using hb
  exact (hnd.getElem_inj_iff (hi := ha') (hj := hb')).1 (by
    rw [List.getElem_map, List.getElem_map]; exact h)

/-- **The rotation of `T` at the head of `L[i]`.** -/
theorem ur_chain_rot {T : KState} (hT : Good T) {i : ℕ} (hi : i < T.UR.length) :
    ∃ a, 0 < a ∧
      T.rotIter? a (2 * (T.active :: T.UR)[i]'(by simp; omega) + 1) = some (2 * T.UR[i]) ∧
      (∀ j, 0 < j → j < a → ∀ z, T.rotIter? j (2 * (T.active :: T.UR)[i]'(by simp; omega) + 1) = some z →
        z / 2 ∉ T.active :: T.UR) ∧
      (∀ j, j < a → ∀ z, T.rotIter? j (2 * (T.active :: T.UR)[i]'(by simp; omega) + 1) = some z →
        ¬ IsTop T z) := by
  classical
  have hiL : i < (T.active :: T.UR).length := by simp; omega
  set e := (T.active :: T.UR)[i] with hedef
  have heL : e ∈ T.active :: T.UR := List.getElem_mem hiL
  have he'L : T.UR[i] ∈ T.active :: T.UR := List.mem_cons_of_mem _ (List.getElem_mem hi)
  have hel := mem_L_lt hT heL
  have he'l := mem_L_lt hT he'L
  have htop : IsTop T (2 * T.UR[i]) := Or.inr (Or.inl ⟨_, List.getElem_mem hi, rfl⟩)
  let s : Fin (2 * T.E.length) := ⟨2 * e + 1, by omega⟩
  let t : Fin (2 * T.E.length) := ⟨2 * T.UR[i], he'l⟩
  have hv : T.vt s.1 = T.vt t.1 := by
    show T.vt (2 * e + 1) = T.vt (2 * T.UR[i])
    rw [vt_bwd, vt_fwd, ur_tail_eq hT hi]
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
      have h3 : 2 * e + 1 = 2 * T.UR[i] := h2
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
    · have hc : (T.active :: T.UR)[m] = c := by omega
      rw [vt_fwd] at hvz
      cases m with
      | zero =>
        have hca : c = T.active := by simpa using hc.symm
        have hpres := hT.inv.wf.ul _ hT.inv.wf.active_mem
        have hnot := hT.inv.snk_pres T.active (by have := mem_L_lt hT (List.mem_cons_self); omega) hpres
        apply hnot
        rw [← hca, hvz, urV_eq_map]
        exact List.mem_map_of_mem heL
      | succ m =>
        have hmU : m < T.UR.length := by simpa using hm
        have hcU : T.UR[m] = c := by simpa using hc
        rw [← hcU, ur_tail_eq hT hmU] at hvz
        have hmi : m = i := L_head_inj hT (by simp; omega) hiL hvz
        subst hmi
        apply Nat.find_min hex hja
        apply Fin.ext
        show (((kmapCM T hT).rot ^ j) s).1 = 2 * T.UR[m]
        rw [hz', hcU]
    · have hc : (T.active :: T.UR)[m] = c := by omega
      rw [vt_bwd, ← hc] at hvz
      have hmi : m = i := L_head_inj hT hm hiL hvz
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
    have hzt : z = 2 * T.UR[i] := by
      apply IsTop.vt_inj hT hzT htop
      rw [hvz, vt_fwd, ur_tail_eq hT hi]
    apply Nat.find_min hex hja
    apply Fin.ext
    show (((kmapCM T hT).rot ^ j) s).1 = 2 * T.UR[i]
    rw [hz', hzt]

/-- **The chain hypotheses of `restrPartIso_glue_chain` for the stubs.** -/
theorem stage_chain_next (ζ : ℕ → Step) (n j : ℕ) {D : Set ℕ}
    (hSh : ∀ e, e < (stageN ζ n).E.length →
      (e ∈ D ↔ e ∈ (stageN ζ n).active :: (stageN ζ n).UR)) {i : ℕ}
    (hi : i < (stageN ζ n).UR.length) :
    StageNext (stageN ζ (n + j)) D
      (2 * ((stageN ζ n).active :: (stageN ζ n).UR)[i]'(by simp; omega) + 1) (2 * (stageN ζ n).UR[i]) := by
  have hT := good_stageN ζ n
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  obtain ⟨a, ha, hr, hnp, hnt⟩ := ur_chain_rot hT hi
  have hiL : i < ((stageN ζ n).active :: (stageN ζ n).UR).length := by simp; omega
  have hsl := mem_L_lt hT (List.getElem_mem hiL)
  have hs : 2 * ((stageN ζ n).active :: (stageN ζ n).UR)[i] + 1 < 2 * (stageN ζ n).E.length := by omega
  have he'L : (stageN ζ n).UR[i] ∈ (stageN ζ n).active :: (stageN ζ n).UR :=
    List.mem_cons_of_mem _ (List.getElem_mem hi)
  have htl := mem_L_lt hT he'L
  have hS : ∀ b, b ≤ a → (stageN ζ (n + j)).rotIter? b _ = (stageN ζ n).rotIter? b _ := fun b hb =>
    rotIter_stage_eq ζ n j hs b fun c hc => hnt c (by omega)
  refine ⟨a, ha, by rw [hS a le_rfl, hr], by omega, ?_, ?_⟩
  · have : 2 * (stageN ζ n).UR[i] / 2 = (stageN ζ n).UR[i] := by omega
    rw [this]
    exact (hSh _ (by omega)).2 he'L
  · intro b hb hba z hz hzD
    rw [hS b hba.le] at hz
    have hzl := (Internal.Quadrant.rotIter_vt hT b _ hs z hz).1
    exact hnp b hb hba z hz ((hSh _ (by omega)).1 hzD.2)

/-- **Anchors at a west time.** -/
theorem west_anchor {T : KState} (hT : Good T) (hW : T.UL = [T.active]) :
    ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ T.active :: T.UR ∧ T.vt s = T.vt d := by
  rintro d (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl)
  · rw [hW] at he
    have hea : e = T.active := by simpa using he
    have hm : 2 * e / 2 ∈ T.active :: T.UR := by
      rw [show 2 * e / 2 = e by omega, hea]; exact List.mem_cons_self
    exact ⟨2 * e, by rw [hea]; exact mem_L_lt hT List.mem_cons_self, hm, rfl⟩
  · have hm : e ∈ T.active :: T.UR := List.mem_cons_of_mem _ he
    exact ⟨2 * e, mem_L_lt hT hm, by rw [show 2 * e / 2 = e by omega]; exact hm, rfl⟩
  · have hne : T.active :: T.UR ≠ [] := by simp
    set c := (T.active :: T.UR).getLast hne with hc
    have hcm : c ∈ T.active :: T.UR := List.getLast_mem hne
    have hcl := mem_L_lt hT hcm
    refine ⟨2 * c + 1, by omega, by rw [show (2 * c + 1) / 2 = c by omega]; exact hcm, ?_⟩
    rw [vt_bwd, vt_bwd, head_lastLR_eq_tz hT]
    unfold tz
    rw [urV_eq_map, List.getLast?_eq_getLast_of_ne_nil (by simp)]
    simp only [Option.getD_some]
    rw [List.getLast_map]

end KState

end BipolarBusemann

end
