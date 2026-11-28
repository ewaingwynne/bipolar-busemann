module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17One
public import BipolarBusemann.Internal.Section4.Thm17Incr
public import BipolarBusemann.Internal.Section4.Thm17Wts
public import BipolarBusemann.Internal.Section4.ZhatLawMain

/-!
# `thm_1_7_iv`: the support of `X(1)` is not a singleton (packet B10b, S17.5)

Almost surely, for every Busemann function `Y` along `{x_k}`, with `ζ̂ = Zhat (shiftSeq ξ 0)`:

* on `{ζ̂ ∈ cyl [east] ∩ B_1}` (first bead the single edge) `Y(1) = -1` (`ae_t17_values`, `Thm17One`);
* on `{ζ̂ ∈ cyl u_{a,b} ∩ B_{a+b}}` (first bead the single face `(a, b)`) `Y(1) ≤ b - 1 - a` (LDP) resp. `Y(1) ≥ b - 1 - a`
  (SDP) (`Thm17Quad`, `Thm17Bridge`).

By BR1 (`zl_br1_isQuadrantLaw`) and the probability identity of Lemma 3.14 (`quadrantLaw_cyl_inter_quadB`) these events have
positive probability when `ω_{a,b} ≠ 0`, and (1.3), (1.4) give `ω_{a,b} ≠ 0` with `a > b` and with `a < b`
(`t17_wts_gt`, `t17_wts_lt`).  The law of `Y(1)` is therefore not a point mass.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory Quiver

theorem t17_cutIdx {ζ : ℕ → Step} (hg : QbGood ζ) {n : ℕ} (hn : 1 ≤ n) (hA : ζ ∈ quadA n)
    (hB : ζ ∈ quadB n) : ∃ j, qbM ζ j + 1 = n := by
  classical
  have hp : (fun n : ℕ => 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n) n := ⟨hn, hA, hB⟩
  refine ⟨Nat.count (fun n : ℕ => 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n) n, ?_⟩
  rw [← qbM_eq hg, qCutTime_eq_nth]
  exact Nat.nth_count hp

local notation "Zh" ξ => Zhat (shiftSeq ξ 0)

theorem t17_measurable_ZwalkN (n : ℕ) : Measurable fun ζ : ℕ → Step => ZwalkN ζ n :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_from_top (f := Step.vec)).comp (measurable_pi_apply i)

theorem t17_measurableSet_quadB (n : ℕ) : MeasurableSet (quadB n) := by
  have : quadB n = ⋂ j : ℕ, ⋂ _ : n ≤ j, {ζ : ℕ → Step | (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1} := by
    ext ζ
    simp [quadB]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (t17_measurable_ZwalkN n).fst (t17_measurable_ZwalkN j).fst

theorem t17_meas (a b : ℕ) : MeasurableSet (t17Cyl a b) := zl_measurableSet_cylL (t17U a b)

theorem t17_meas1 : MeasurableSet t17Cyl1 := zl_measurableSet_cylL [Step.east]

theorem ae_t17_values (W : Weights) (xdp : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℤ → ℤ,
    BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => Y k.1) →
    ((Zh ξ) ∈ t17Cyl1 ∩ quadB 1 → Y 1 = -1) ∧
    (∀ a b : ℕ+, (Zh ξ) ∈ t17Cyl a b ∩ quadB (a + b) →
      (xdp = XDPKind.ldp → Y 1 ≤ (b : ℤ) - 1 - a) ∧ (xdp = XDPKind.sdp → (b : ℤ) - 1 - a ≤ Y 1)) := by
  filter_upwards [ae_east_admissible W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W, ae_hatCtx W]
    with ξ hadm hO hctx Y hY
  obtain ⟨u, hu, hBus⟩ := hY
  have hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hR := hR_of_oscZ hO
  have hA := hadm u hu'
  have c0 : HatCtx ξ 0 := hctx 0 0 (by
    have := tauK_pos hR 0
    rw [eta_zero] at this
    exact this)
  have c1 : HatCtx ξ (eta (shiftSeq ξ 0) 1) := hctx 1 _ (tauK_pos hR 1)
  have hu0 : hpNat (u 0) = endId (shiftSeq ξ 0) 0 false :=
    Option.some.inj ((hu' 0).symm.trans (xk_zero _))
  have hu1' : hpNat (u 1) = endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) 1) false :=
    Option.some.inj ((hu' 1).symm.trans (xk_pos hR (k := 1) one_pos))
  have hu1 : hpNat (u 1) = endId (shiftSeq ξ 0) 0 true := by
    obtain ⟨-, -, h3⟩ := t17_edge hR 0
    rw [eta_zero, edgeEnd_lamId] at h3
    have := Option.some.inj h3
    rw [hu1']
    exact this.symm
  obtain ⟨ee⟩ := t17_hom hR hu' 0
  have hg : QbGood (Zh ξ) := c0.hg
  refine ⟨fun hζ => ?_, fun a b hζ => ?_⟩
  · -- single-edge bead
    have h1 := t17_one_of_cyl hζ.1 hg.1 hζ.2
    obtain ⟨j, hj⟩ := t17_cutIdx hg (n := 1) le_rfl h1.hA hζ.2
    have hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) 1 := by
      have : qbM (Zh ξ) j = 0 := by omega
      unfold qbCutVtx
      rw [this]
      exact congrArg _ h1.zid
    obtain ⟨k, hk, hY1⟩ := t17_bridge c0 c1 xdp u ⟨ee⟩ hu0 hu1 hu1' hA Y hBus le_rfl hcut
      ⟨Quiver.Path.nil⟩ (T17One.dist_one xdp)
    have h2 := (h1.dist_zero xdp).symm.trans hk
    have h3 : (1 : ℕ) = k := by exact_mod_cast h2
    rw [hY1, ← h3]
    norm_num
  · have ha : 1 ≤ (a : ℕ) := a.pos
    have hb : 1 ≤ (b : ℕ) := b.pos
    have hS := t17_st ha hb hζ.1 hg.1 hζ.2
    obtain ⟨j, hj⟩ := t17_cutIdx hg (n := (a : ℕ) + b) (by omega) (t17_quadA ha hb hζ.1) hζ.2
    have hcut : qbCutVtx (Zh ξ) j = hpOf (Zh ξ) b := by
      have : qbM (Zh ξ) j = (a : ℕ) + b - 1 := by omega
      unfold qbCutVtx
      rw [this]
      exact congrArg _ hS.zid
    obtain ⟨k, hk, hY1⟩ := t17_bridge c0 c1 xdp u ⟨ee⟩ hu0 hu1 hu1' hA Y hBus hb hcut
      (hS.hreach (v := 1) (by omega)) (hS.dist_one xdp)
    have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      have h1 := hS.ldp_zero
      rw [hk] at h1
      have h2 : (a : ℕ) ≤ k := by exact_mod_cast h1
      rw [hY1, hb1]
      omega
    · subst h
      have h1 := hS.sdp_zero
      rw [hk] at h1
      have h2 : k ≤ (a : ℕ) := by exact_mod_cast h1
      rw [hY1, hb1]
      omega

theorem t17_iv (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} := by
  rintro ⟨c, hc⟩
  have hm1 : Measurable fun ξ => X ξ 1 := (measurable_pi_apply (1 : ℤ)).comp hX
  have hnull : W.lawZ {ξ | X ξ 1 ≠ c} = 0 := by
    have h1 := Measure.measure_compl_support (μ := W.lawZ.map fun ξ => X ξ 1)
    rw [hc, Measure.map_apply hm1 (measurableSet_singleton c).compl] at h1
    exact h1
  have hae : ∀ᵐ ξ ∂W.lawZ, X ξ 1 = c := by
    rw [ae_iff]
    exact hnull
  have hvals := ae_t17_values W xdp
  have hμ := zl_br1_isQuadrantLaw W
  have hpos : ∀ S : Set (ℕ → Step), MeasurableSet S → 0 < (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) S →
      0 < W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' S) := fun S hS h => by
    rwa [Measure.map_apply_of_aemeasurable (zl_aemeasurable_Zhat_shift W) hS] at h
  -- the single-edge bead forces `c = -1`
  have hc1 : c = -1 := by
    by_contra hne
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl1 ∩ quadB 1)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      exact hne (hcξ.symm.trans ((hvξ (fun k => X ξ k) hBξ).1 hmem))
    exact (hpos _ (t17_meas1.inter (t17_measurableSet_quadB 1)) (t17_prob_one_pos W hμ)).ne' h0
  subst hc1
  cases xdp with
  | ldp =>
    obtain ⟨a, b, hab, hω⟩ := t17_wts_gt W
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl a b ∩ quadB (a + b))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      have := ((hvξ (fun k => X ξ k) hBξ).2 a b hmem).1 rfl
      have hab' : (b : ℤ) < a := by exact_mod_cast hab
      omega
    exact (hpos _ ((t17_meas a b).inter (t17_measurableSet_quadB _)) (t17_prob_pos W hμ a b hω)).ne' h0
  | sdp =>
    obtain ⟨a, b, hab, hω⟩ := t17_wts_lt W
    have h0 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' (t17Cyl a b ∩ quadB (a + b))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hB, hae, hvals] with ξ hBξ hcξ hvξ hmem
      have := ((hvξ (fun k => X ξ k) hBξ).2 a b hmem).2 rfl
      have hab' : (a : ℤ) < b := by exact_mod_cast hab
      omega
    exact (hpos _ ((t17_meas a b).inter (t17_measurableSet_quadB _)) (t17_prob_pos W hμ a b hω)).ne' h0

end BipolarBusemann.Internal.Section4

end
