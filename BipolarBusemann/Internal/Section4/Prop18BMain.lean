module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18BIncr
public import BipolarBusemann.Internal.Section4.Prop18BLeft
public import BipolarBusemann.Internal.Section4.Prop18BHead
public import BipolarBusemann.Internal.Section4.Prop18BStage
public import BipolarBusemann.Internal.Section4.Prop18BBridge
public import BipolarBusemann.Internal.Section4.Thm17Main
public import BipolarBusemann.Internal.Section4.CompareStart

/-!
# `prop_1_8_iv`: the support of the law of `Y(1)` is not a singleton (packet B12b)

With `ζ̂ = Zhat (shiftSeq ξ 0)` and `y_1` the head of the first edge of `β_0`, which is `λ_{jdict g}` for the first
upper-left edge `λ̂_g` of the stage of `Ẑ` at the end of the first excursion (`p18b_bedge_zero`):

* on `{ζ̂ ∈ cyl [east] ∩ B_1}`, `g = 0`, `y_1 = x_1`, and `Y(1) = -1`;
* on `{ζ̂ ∈ cyl u_{a,b} ∩ B_{a+b}}`, `g = b` (the first excursion contains the first bead, `p18b_time_ge`), `y_1` is the
  first interior vertex of the left boundary of the face `(a, b)`, `XDP(y_1, z) = a - 1` and `Y(1) = a - 1 - XDP(0, z)`,
  which is `≤ a - 1 - b` for LDP and `≥ a - 1 - b` for SDP.

Taking `a < b` (LDP) resp. `a > b` (SDP), (1.3), (1.4), gives a second value different from `-1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant MeasureTheory Quiver

local notation "Zh" ξ => Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))

theorem p18b_u1 {ξ : ℤ → Step} (hc : CmpCtx ξ 0) {g : ℕ}
    (hbe : bedge (shiftSeq ξ 0) 0 = lamId (shiftSeq ξ 0) (jdict (shiftSeq ξ 0) g))
    {u1 : HalfPlane (shiftSeq ξ 0)} (hy1 : yVtx (shiftSeq ξ 0) 1 = some (hpNat u1)) :
    u1 = (hatToHalf0 ξ 0 (usedEnd ξ 0 g true)).1 := by
  have hL : ∀ c : ℤ, ∃ n, Lw1 (shiftSeq ξ 0) n ≤ c := hc.hL
  have hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c := hc.hR
  have h1 := yVtx_eq_bvtx hL hR 1
  have h2 := bedge_end hL hR 0
  rw [hbe, edgeEnd_lamId] at h2
  have e1 : hpNat u1 = bvtx (shiftSeq ξ 0) 1 := Option.some.inj (hy1.symm.trans h1)
  have e2 : endId (shiftSeq ξ 0) (jdict (shiftSeq ξ 0) g) true = bvtx (shiftSeq ξ 0) 1 :=
    Option.some.inj h2
  have e3 := hatToHalf0_endId hc (usedEnd ξ 0 g true) g true rfl
  change u1 = _
  have : hpNat u1 = (hatToHalf0 ξ 0 (usedEnd ξ 0 g true)).1 := by
    rw [e1, ← e2, e3]
    simp
  exact this

theorem p18b_lam_b {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) :
    lamId ζ b = b := by
  have := p18b_stage_UL ha hb hζ (t := 0) (by omega)
  simp only [add_zero] at this
  unfold lamId KState.active
  rw [this]
  simp

theorem p18b_ends_b {a b : ℕ} {ζ : ℕ → Step} {m : ℕ} (h : T17St a b m ζ) (hζ : ζ ∈ t17Cyl a b) :
    endId ζ b false = 0 ∧ endId ζ b true = t17lch a b 1 := by
  have hlam := p18b_lam_b h.ha h.hb hζ
  have hbm : b ≤ m := by have := h.hm; have := h.ha; omega
  have := t17_edge_ends h.hends (e := b + 0) (p := (t17lch a b 0, t17lch a b (0 + 1)))
    (t17Ends_left (by have := h.ha; omega))
  obtain ⟨-, h1, h2⟩ := this
  rw [add_zero, ← hlam] at h1 h2
  constructor
  · rw [endId_eq_edge_ends ζ hbm false, hlam]
    simp only [Bool.false_eq_true, if_false]
    rw [hlam] at h1
    simpa [t17lch] using h1
  · rw [endId_eq_edge_ends ζ hbm true, hlam]
    simp only [if_true]
    rw [hlam] at h2
    simpa using h2

theorem ae_p18_values (W : Weights) (xdp : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℕ → ℤ,
    BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y k.1.toNat) →
    ((Zh ξ) ∈ t17Cyl1 ∩ quadB 1 → Y 1 = -1) ∧
    (∀ a b : ℕ+, (Zh ξ) ∈ t17Cyl a b ∩ quadB (a + b) →
      (xdp = XDPKind.ldp → Y 1 ≤ (a : ℤ) - 1 - b) ∧ (xdp = XDPKind.sdp → (a : ℤ) - 1 - b ≤ Y 1)) := by
  filter_upwards [ae_east_admissible_tails W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W,
    ae_hatCtx W, cmpCtx_zero_ae W, ae_qbGood_hat W] with ξ hadm hO hctx hcmp hqb Y hY
  obtain ⟨u, hu, hBus⟩ := hY
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  have hu' : ∀ k : ℤ, k ∈ Set.Ici (0 : ℤ) → yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) :=
    fun k hk => hu k hk
  have hmem0 : (0 : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 le_rfl
  have hmem1 : (1 : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 zero_le_one
  have hA := hadm (Set.Ici 0) u fun k hk => by
    obtain ⟨m, hm⟩ := yVtx_tail hL k.toNat
    refine ⟨m, ?_⟩
    have := (hu' k hk).symm.trans (by rw [yVtx_eq_bvtx hL hR])
    exact (Option.some.inj this).trans hm
  have c0 : HatCtx ξ 0 := hctx 0 0 (by
    have := tauK_pos hR 0
    rw [eta_zero] at this
    exact this)
  have hg : QbGood (Zh ξ) := c0.hg
  have hy0 : yVtx (shiftSeq ξ 0) 0 = some (hpNat (u 0)) := hu' 0 hmem0
  have hy1 : yVtx (shiftSeq ξ 0) 1 = some (hpNat (u 1)) := hu' 1 hmem1
  have hu0 : hpNat (u 0) = endId (shiftSeq ξ 0) 0 false := by
    have := (hy0.symm.trans (yVtx_eq_bvtx hL hR 0))
    rw [Option.some.inj this]
    exact y_bvtx_zero_eq hL
  obtain ⟨ee⟩ := p18b_hom hL hR (a := u 0) (b := u 1) (j := 0) hy0 hy1
  have hG : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL, hR⟩
  have hnnZ : ∀ j, 0 ≤ (ZwalkN (Zhat (shiftSeq ξ 0)) j).1 := hg.1
  have hbridge := fun (a1 : QV ξ 0) (ha1 : (hatPlaneVtx ξ ((0 : ℕ) : ℤ) a1 : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈
        hatReachSet ξ ((0 : ℕ) : ℤ)) (hu1 : u 1 = (hatToHalf0 ξ 0 a1).1) (b j n : ℕ) (hb : 1 ≤ b)
      (hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) b) (hr1 : Quiver.Reachable a1.1 (hpOf (Zh ξ) b))
      (hd1 : XDPKind.dist (V := HalfPlane (Zh ξ)) xdp a1.1 (hpOf (Zh ξ) b) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞)) =>
    p18b_bridge c0 xdp u ⟨ee⟩ hu0 a1 ha1 hu1 hA Y hBus hb hcut hr1 hd1
  refine ⟨fun hζ => ?_, fun a b hζ => ?_⟩
  · -- single-edge bead
    have h1 := t17_one_of_cyl hζ.1 hg.1 hζ.2
    have hhead := p18b_head_edge hζ.1 hζ.2 (NLk (shiftSeq ξ 0) 0 - 1)
    have hbe := p18b_bedge_zero hG hnnZ (g := 0) (Nat.zero_le _)
      (by rw [lamId_zero']; exact hhead)
    have hu1 := p18b_u1 hcmp hbe hy1
    obtain ⟨j, hj⟩ := t17_cutIdx hg (n := 1) le_rfl h1.hA hζ.2
    have hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) 1 := by
      have : qbM (Zh ξ) j = 0 := by omega
      unfold qbCutVtx
      rw [this]
      exact congrArg _ h1.zid
    obtain ⟨q⟩ := t17_root_edge ξ
    have ha1 := hatReach_of_path c0 (Quiver.Path.nil.cons q) (hatRoot_mem c0)
    obtain ⟨k, hk, hY1⟩ := hbridge (usedEnd ξ 0 0 true) ha1 hu1 1 j 0 le_rfl hcut ⟨Quiver.Path.nil⟩
      (T17One.dist_one xdp)
    have h2 := (h1.dist_zero xdp).symm.trans hk
    have h3 : (1 : ℕ) = k := by exact_mod_cast h2
    rw [hY1, ← h3]
    norm_num
  · have ha : 1 ≤ (a : ℕ) := a.pos
    have hb : 1 ≤ (b : ℕ) := b.pos
    have hS := t17_st ha hb hζ.1 hg.1 hζ.2
    have hsh : shiftSeq ξ ((NRk (shiftSeq ξ 0) 1 : ℕ) : ℤ) = shiftN (NRk (shiftSeq ξ 0) 1) (shiftSeq ξ 0) :=
      shiftSeq_natCast ξ _
    have hnn' : ∀ j, 0 ≤ (ZwalkN (Zhat (shiftN (NRk (shiftSeq ξ 0) 1) (shiftSeq ξ 0))) j).1 := by
      rw [← hsh]
      exact (hqb _).1
    have hT := p18b_time_ge hG hnn' (b := b) (p18b_L_at_b ha hb hζ.1)
    have hlam := p18b_lam_b ha hb hζ.1
    have hlam' : lamId (Zhat (shiftSeq ξ 0)) b = b := hlam
    have hhead := p18b_head_face ha hb hζ.1 hg.1 hζ.2 _ hT
    have hbe := p18b_bedge_zero hG hnnZ (g := b) hT (by rw [hlam']; exact hhead)
    have hu1 := p18b_u1 hcmp hbe hy1
    obtain ⟨hend0, hend1⟩ := p18b_ends_b hS hζ.1
    have hL1 : (usedEnd ξ 0 b true).1 = hpOf (Zh ξ) (t17lch a b 1) := hend1
    obtain ⟨j, hj⟩ := t17_cutIdx hg (n := (a : ℕ) + b) (by omega) (t17_quadA ha hb hζ.1) hζ.2
    have hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) b := by
      have : qbM (Zh ξ) j = (a : ℕ) + b - 1 := by omega
      unfold qbCutVtx
      rw [this]
      exact congrArg _ hS.zid
    have hedge : hatRoot ξ 0 ⟶ usedEnd ξ 0 b true := by
      refine ⟨lamId (Zh ξ) b, ⟨b, rfl⟩, ?_, ?_⟩
      · change edgeEnd _ _ false = some (endId (Zh ξ) 0 false)
        rw [edgeEnd_lamId, hend0, endId_zero_false]
      · exact edgeEnd_lamId _ b true
    have ha1 := hatReach_of_path c0 (Quiver.Path.nil.cons hedge) (hatRoot_mem c0)
    have hpath : Quiver.Reachable (usedEnd ξ 0 b true).1 (hpOf (Zh ξ) b) := by
      have key := hS.path_left1 a ha le_rfl
      have e : t17lch a b a = b := by simp [t17lch]
      rw [e] at key
      obtain ⟨r, -⟩ := key
      rw [hL1]
      exact ⟨r⟩
    have hd1 : XDPKind.dist (V := HalfPlane (Zh ξ)) xdp (usedEnd ξ 0 b true).1 (hpOf (Zh ξ) b) =
        ((((a : ℕ) - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      rw [hL1]
      exact hS.dist_left xdp
    obtain ⟨k, hk, hY1⟩ := hbridge (usedEnd ξ 0 b true) ha1 hu1 b j _ hb hcut hpath hd1
    have ha1' : (((a : ℕ) - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      have h1 := hS.ldp_zero_ge
      rw [hk] at h1
      have h2 : (b : ℕ) ≤ k := by exact_mod_cast h1
      rw [hY1, ha1']
      omega
    · subst h
      have h1 := hS.sdp_zero_le
      rw [hk] at h1
      have h2 : k ≤ (b : ℕ) := by exact_mod_cast h1
      rw [hY1, ha1']
      omega

theorem p18_iv (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} := by
  rintro ⟨c, hc⟩
  have hm1 : Measurable fun ξ => Y ξ 1 := (measurable_pi_apply (1 : ℕ)).comp hY
  have hnull : W.lawZ {ξ | Y ξ 1 ≠ c} = 0 := by
    have h1 := Measure.measure_compl_support (μ := W.lawZ.map fun ξ => Y ξ 1)
    rw [hc, Measure.map_apply hm1 (measurableSet_singleton c).compl] at h1
    exact h1
  have hae : ∀ᵐ ξ ∂W.lawZ, Y ξ 1 = c := by
    rw [ae_iff]
    exact hnull
  have hvals := ae_p18_values W xdp
  have hμ := zl_br1_isQuadrantLaw W
  have hpos : ∀ S : Set (ℕ → Step), MeasurableSet S → 0 < (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) S →
      0 < W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' S) := fun S hS h => by
    rwa [Measure.map_apply_of_aemeasurable (zl_aemeasurable_Zhat_shift W) hS] at h
  have hc1 : c = -1 := by
    by_contra hne
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl1 ∩ quadB 1)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      exact hne (hcξ.symm.trans ((hvξ (Y ξ) hBξ).1 hmem))
    exact (hpos _ (t17_meas1.inter (t17_measurableSet_quadB 1)) (t17_prob_one_pos W hμ)).ne' h0
  subst hc1
  cases xdp with
  | ldp =>
    obtain ⟨a, b, hab, hω⟩ := t17_wts_lt W
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl a b ∩ quadB (a + b))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      have := ((hvξ (Y ξ) hBξ).2 a b hmem).1 rfl
      have hab' : (a : ℤ) < b := by exact_mod_cast hab
      omega
    exact (hpos _ ((t17_meas a b).inter (t17_measurableSet_quadB _)) (t17_prob_pos W hμ a b hω)).ne' h0
  | sdp =>
    obtain ⟨a, b, hab, hω⟩ := t17_wts_gt W
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl a b ∩ quadB (a + b))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      have := ((hvξ (Y ξ) hBξ).2 a b hmem).2 rfl
      have hab' : (b : ℤ) < a := by exact_mod_cast hab
      omega
    exact (hpos _ ((t17_meas a b).inter (t17_measurableSet_quadB _)) (t17_prob_pos W hμ a b hω)).ne' h0

end BipolarBusemann.Internal.Section4

end
