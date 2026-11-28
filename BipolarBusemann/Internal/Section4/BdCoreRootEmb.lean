module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreRoot
public import BipolarBusemann.Internal.Section4.BdCoreRootHat
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# The rightmost out-edge at the root `λ_n^-` of `M_{n,∞}`, inside `M_{0,∞}` (packet BD-CORE, root closure)

The stage `s` of `ζ_n` embeds in the stage `S` of `ζ_0` run `n` steps longer (`EmbV`).  At the vertex `r = ψ 0`
(`= λ_n^-`) every present out-dart of `S` is the image of a present out-dart of `s` at the source vertex `0`
(this is `CmpCtx.hmin`).  The non-zero ones are not rightmost in `S` (their right neighbour in `s` is a present
out-dart, and the rotation is transported off the outer cycle of `s`), and the image of the dart `0` is rightmost
(`bd_root_F3`).  Hence `rightOutHalf ζ_0 λ_n^- = λ_n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- Non-zero present out-darts at the source are not rightmost in the larger stage. -/
theorem bd_root_F2 {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hV : EmbV s S π ψ)
    (hR : RootInv s) {d : ℕ} (hd : d < 2 * s.E.length) (hpf : s.presentFwd d = true)
    (hvt : s.vt d = 0) (hne : d ≠ 0) : S.isRightOut (pD π d) = false := by
  have hL := hV.emb.loc
  obtain ⟨hno, y, hrn, hylt, hpfy, hyd⟩ := bd_zero_data hs hR hd hpf hvt hne
  have hpr := ((presentFwd_iff hd).1 hpf).2
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  obtain ⟨-, hnoS, hphi, -⟩ := Loc.phi_transport hs hS hL hd1 hno
  have hphi' : s.phi? (d ^^^ 1) = some y := by unfold KState.rightNb at hrn; exact hrn
  rw [hphi', pD_xor1] at hphi
  have hrnS : S.rightNb (pD π d) = some (pD π y) := by
    unfold KState.rightNb; simpa using hphi
  have hpryy := ((presentFwd_iff hylt).1 hpfy).2
  have hP1 := presentFwd_pD hL hd hpr
  have hP2 := presentFwd_pD hL hylt hpryy
  rw [pD_xor1] at hnoS
  unfold KState.isRightOut
  have hne' : pD π y ≠ pD π d := fun h => hyd (bd_pD_inj hV hylt hd h)
  rw [hrnS]
  simp [hP1, hP2, hpf, hpfy, hnoS, hne']

/-- The image of the dart `0` is rightmost, granted that all present out-darts of `S` at `ψ 0` are images. -/
theorem bd_root_F3 {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hV : EmbV s S π ψ)
    (hR : RootInv s)
    (hF1 : ∀ X, S.presentFwd X = true → S.vt X = ψ 0 →
      ∃ d, d < 2 * s.E.length ∧ s.presentFwd d = true ∧ s.vt d = 0 ∧ X = pD π d) :
    S.isRightOut (pD π 0) = true := by
  have hL := hV.emb.loc
  have hw := hs.inv.wf
  have hl0 : 0 < s.E.length := hR.e0.1
  have hlt0 : 0 < 2 * s.E.length := by omega
  have hpf0 : s.presentFwd 0 = true := by
    rw [presentFwd_iff hlt0]; exact ⟨by norm_num, hR.e0.2.1⟩
  have hv0 : s.vt 0 = 0 := by unfold KState.vt; rw [if_pos (by norm_num)]; exact hR.e0.2.2
  have h1 : (1 : ℕ) ∈ s.outerCycle :=
    mem_outerCycle_iff.2 (Or.inr (Or.inr (Or.inl ⟨0, hR.lr0, by norm_num⟩)))
  have hpfS : S.presentFwd (pD π 0) = true := by
    rw [presentFwd_pD hL hlt0 hR.e0.2.1]; exact hpf0
  have hD0lt : pD π 0 < 2 * S.E.length := pD_lt hL.lt hlt0
  have hD1lt : pD π 0 ^^^ 1 < 2 * S.E.length := xor1_lt hD0lt
  by_cases ho : (pD π 0 ^^^ 1) ∈ S.outerCycle
  · simp [KState.isRightOut, hpfS, ho]
  have hph := phi?_eq hS ⟨pD π 0 ^^^ 1, hD1lt⟩
  set Y := (phiOf hS ⟨pD π 0 ^^^ 1, hD1lt⟩).1 with hYdef
  have hYlt : Y < 2 * S.E.length := (phiOf hS ⟨pD π 0 ^^^ 1, hD1lt⟩).2
  have hrn : S.rightNb (pD π 0) = some Y := by unfold KState.rightNb; exact hph
  have hphiY : S.phi? (pD π 0 ^^^ 1) = some Y := hph
  unfold KState.isRightOut
  rw [hrn]
  by_cases hYD : Y = pD π 0
  · simp [hpfS, hYD]
  by_cases hpY : S.presentFwd Y = true
  · exfalso
    have hvY : S.vt Y = ψ 0 := by
      rw [hYdef, Good.vt_phi hS ⟨pD π 0 ^^^ 1, hD1lt⟩]
      have := vt_xor1 S (pD π 0 ^^^ 1)
      rw [xor1_xor1] at this
      show S.en (pD π 0 ^^^ 1) = ψ 0
      rw [← this, vt_pD hL hlt0, hv0]
    obtain ⟨dy, hdy, hpfy, hvy, hYe⟩ := hF1 Y hpY hvY
    have hdyev : dy % 2 = 0 := ((presentFwd_iff hdy).1 hpfy).1
    have hdypr := ((presentFwd_iff hdy).1 hpfy).2
    by_cases hoy : dy ∈ s.outerCycle
    · -- then `Y` is on the outer cycle of `S`, and so is `pD π 0 ^^^ 1`
      have hYo : Y ∈ S.outerCycle := by
        rcases mem_outerCycle_iff.1 hoy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, _, h⟩ | ⟨a, _, h⟩
        · obtain ⟨P, hP⟩ := hV.emb.ul
          have hmem : π a ∈ S.UL := by
            rw [hP]; exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)
          rw [hYe, pD_fwd]; exact mem_outerCycle_iff.2 (Or.inl ⟨π a, hmem, rfl⟩)
        · have := hw.ur a ha
          have hpr' : (s.edge (2 * a / 2)).missing = false := hdypr
          simp at hpr'; rw [this] at hpr'; simp at hpr'
        · omega
        · omega
      exact ho (bd_phi_outer_inv hS hD1lt hYo hphiY)
    · have hl := leftNb_of_phi hS hD1lt hphiY
      rw [xor1_xor1] at hl
      have hlt := leftNb_transport hs hS hL hdy hoy
      rw [hYe] at hl
      rw [hl] at hlt
      obtain ⟨z, hz⟩ : ∃ z, s.leftNb dy = some z := ⟨_, leftNb_eq_rot hs ⟨dy, hdy⟩⟩
      rw [hz] at hlt
      simp only [Option.map_some, Option.some.injEq] at hlt
      have hzlt := leftNb_lt hs hdy hz
      have hz0 : z = 0 := bd_pD_inj hV hzlt hlt0 hlt.symm
      subst hz0
      obtain ⟨-, hph0⟩ := phi_of_leftNb hs hdy hz
      exact hoy (bd_phi_outer hs (by simpa using h1) hph0)
  · simp [hpfS, hpY]

variable {ξ : ℤ → Step} {n : ℕ}

theorem bd_root_hmin_ge (hc : CmpCtx ξ n) {t' : ℕ}
    (h : endId (shiftSeq ξ 0) t' false = endId (shiftSeq ξ 0) n false) : n ≤ t' := by
  by_contra hlt
  exact hc.hmin t' (by omega) h

theorem bd_rightOut_root_stage (hc : CmpCtx ξ n) (K : ℕ) :
    (stageN (shiftSeq ξ 0) (n + K)).rightOut (endId (shiftSeq ξ 0) n false) =
      some (lamId (shiftSeq ξ 0) n) := by
  set ζ' := shiftSeq ξ (n : ℤ) with hζ'
  set ζ₀ := shiftSeq ξ 0 with hζ₀
  have hζ : ∀ m, ζ₀ (n + m) = ζ' m := fun m => by
    have := shiftSeq_shift ξ (show (0 : ℤ) ≤ (n : ℤ) by omega) m
    simpa using this
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run (ζ := ζ') (ζ' := ζ₀) n hζ K
  have hs := good_stageN ζ' K
  have hS := good_stageN ζ₀ (n + K)
  have hR := rootInv_stageN ζ' K
  have hL := hV.emb.loc
  obtain ⟨hend, hendlt⟩ := endId_embV hV hlam (le_refl 0 |>.trans (Nat.zero_le K)) false
  have hr0 : endId ζ' 0 false = 0 := BipolarBusemann.Internal.Quadrant.endId_zero_false ζ'
  rw [hr0, add_zero] at hend
  have hl0 : 0 < 2 * (stageN ζ' K).E.length := by have := hR.e0.1; omega
  have hv0 : (stageN ζ' K).vt 0 = 0 := by
    unfold KState.vt; rw [if_pos (by norm_num)]; exact hR.e0.2.2
  have hlam0 : lamId ζ' 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
  have hπ0 : π 0 = lamId ζ₀ n := by
    have := hlam 0 (Nat.zero_le K); rw [hlam0] at this; simpa using this
  -- (F1)
  have hF1 : ∀ X, (stageN ζ₀ (n + K)).presentFwd X = true → (stageN ζ₀ (n + K)).vt X = ψ 0 →
      ∃ d, d < 2 * (stageN ζ' K).E.length ∧ (stageN ζ' K).presentFwd d = true ∧
        (stageN ζ' K).vt d = 0 ∧ X = pD π d := by
    intro X hpX hvX
    have hXlt := bd_presentFwd_lt hpX
    obtain ⟨hXev, hXpr⟩ := (presentFwd_iff hXlt).1 hpX
    obtain ⟨t', ht'le, hlt'⟩ := present_is_lam ζ₀ (n + K) (X / 2) (by omega) hXpr
    have htail : ((stageN ζ₀ (n + K)).edge (X / 2)).tail = ψ 0 := by
      rw [← hvX]; unfold KState.vt; rw [if_pos hXev]
    have h1 : endId ζ₀ t' false = endId ζ₀ n false := by
      rw [endId_eq_edge_ends ζ₀ ht'le false, hlt', hend]; simpa using htail
    have hge := bd_root_hmin_ge hc h1
    obtain ⟨t, rfl⟩ : ∃ t, t' = n + t := ⟨t' - n, by omega⟩
    have htK : t ≤ K := by omega
    have hdlt : 2 * lamId ζ' t < 2 * (stageN ζ' K).E.length := by
      have := lamId_lt_ext ζ' htK; omega
    have hpr : ((stageN ζ' K).edge (lamId ζ' t)).missing = false :=
      stageN_present ζ' htK (lamId_lt ζ' t) (lamId_present ζ' t)
    have hpfd : (stageN ζ' K).presentFwd (2 * lamId ζ' t) = true := by
      rw [presentFwd_iff hdlt]; refine ⟨by omega, ?_⟩
      have : 2 * lamId ζ' t / 2 = lamId ζ' t := by omega
      rw [this]; exact hpr
    have hXd : X = pD π (2 * lamId ζ' t) := by
      rw [pD_fwd, hlam t htK]; omega
    refine ⟨2 * lamId ζ' t, hdlt, hpfd, ?_, hXd⟩
    have h2 := vt_pD hL hdlt
    rw [← hXd, hvX] at h2
    have h3 : (stageN ζ' K).vt (2 * lamId ζ' t) < (stageN ζ' K).nv := vt_lt_nv hs hdlt
    have h4 : (0 : ℕ) < (stageN ζ' K).nv := vt_lt_nv hs hl0 |> fun h => by rw [hv0] at h; exact h
    exact hV.inj _ _ h3 h4 h2.symm
  -- the selector
  have hD0 := bd_root_F3 hs hS hV hR hF1
  unfold KState.rightOut
  have hfil : ((stageN ζ₀ (n + K)).outDarts (endId ζ₀ n false)).filter (stageN ζ₀ (n + K)).isRightOut =
      [pD π 0] := by
    have hnd := (outDarts_nodup (stageN ζ₀ (n + K)) (endId ζ₀ n false)).filter
      (stageN ζ₀ (n + K)).isRightOut
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 ?_)
    intro X
    simp only [List.mem_singleton]
    constructor
    · intro hx
      rw [List.mem_filter] at hx
      obtain ⟨hxo, hxr⟩ := hx
      obtain ⟨hXlt, hXpf, hXvt⟩ := mem_outDarts.mp hxo
      obtain ⟨d, hdlt, hdpf, hdvt, hXd⟩ := hF1 X hXpf (by rw [hXvt, hend])
      by_contra hne
      have hd0 : d ≠ 0 := fun h => hne (by rw [hXd, h])
      have := bd_root_F2 hs hS hV hR hdlt hdpf hdvt hd0
      rw [hXd, this] at hxr; exact absurd hxr (by simp)
    · rintro rfl
      rw [List.mem_filter]
      refine ⟨mem_outDarts.mpr ⟨pD_lt hL.lt hl0, ?_, ?_⟩, hD0⟩
      · rw [presentFwd_pD hL hl0 hR.e0.2.1]
        rw [presentFwd_iff hl0]; exact ⟨by norm_num, hR.e0.2.1⟩
      · rw [vt_pD hL hl0, hv0, hend]
  rw [hfil]
  simp only [pD_div, hπ0]

theorem rightOutHalf_root_shift (hc : CmpCtx ξ n) :
    rightOutHalf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) = some (lamId (shiftSeq ξ 0) n) := by
  unfold rightOutHalf
  apply BipolarBusemann.Internal.Quadrant.evLim_eq_some
  rw [Filter.eventually_atTop]
  exact ⟨n, fun k hk => by
    obtain ⟨K, rfl⟩ : ∃ K, k = n + K := ⟨k - n, by omega⟩
    exact bd_rightOut_root_stage hc K⟩

end BipolarBusemann.Internal.Section4

end
