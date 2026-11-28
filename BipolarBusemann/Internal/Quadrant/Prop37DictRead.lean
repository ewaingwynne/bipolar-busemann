/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Pin

/-!
# Prop 3.7, the ball readings of the finite sides are eventually correct (packet G6b; G3, G4)

* `ksubdm_to_ksub`: a `KSubDM` restriction rooted (as a rotation system) at a dart is a `KSub` witness;
* `ofRel_some`: unfolding of `MapWM.ofRel`;
* `read_correct_eventually`: for every radius `r` there is `s0` such that for `s ≥ s0` every defined
  reading `gRead side r (sideMapZ side q X s ζ)` is the radius-`r` ball class of `qSideMap`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod
  BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

def ksubdm_to_ksub {s : KState} {N : ℕ} {D : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KSubDM s D ∅ o M) (g0 : Fin N) {r0 : ℕ} (h0 : (K.e g0).1 = r0) :
    KSub s D ∅ r0 (dmRF M g0) where
  e := K.e
  edgeInv x := K.edgeInv x
  rot x := K.rot x
  missing x := by
    have := K.missing x
    simp only [dmRF, decide_eq_true_eq, Set.mem_empty_iff_false, false_or] at this ⊢
    exact this
  tail x := by
    have := K.tail x
    simp only [dmRF, decide_eq_true_eq, decide_eq_false_iff_not]
    exact this
  root := h0

theorem ofRel_some {R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop} {c : MapWM}
    (h : MapWM.ofRel R = some c) :
    ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N)) (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic),
      R N M ∧ MapWM.mk M hM = c := by
  unfold MapWM.ofRel at h
  by_cases hex : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c
  · rw [dif_pos hex] at h
    rw [← Option.some.inj h]
    exact hex.choose_spec.1
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

theorem gRead_rep {side : Bool} {r : ℕ} {o : Option MapWM} {c : BallClass}
    (h : gRead side r o = some c) :
    ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N)) (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic),
      o = some (MapWM.mk M hM) := by
  unfold gRead at h
  by_cases hex : ∃! c : BallClass, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (d : Fin N),
      o = some (MapWM.mk M hM) ∧ Qroot side M d ∧ ballCls (dmRF M d) r = c
  · obtain ⟨N, M, hM, d, ho, -⟩ := hex.choose_spec.1
    exact ⟨N, M, hM, ho⟩
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

theorem sideMapZ_eq_ofRel (X : XDPKind) (q side : Bool) (s : ℕ) {p : ℕ → ℕ}
    (hqg : qGeod q X ζ 0 = some p) :
    sideMapZ side q X s ζ = MapWM.ofRel (fun _ M => ∃ e0, markEdgeZ ζ side = some e0 ∧
      ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅
        (2 * e0 + (if side then 0 else 1)) M)) := by
  unfold sideMapZ; rw [hqg]; rfl

/-- **Eventual correctness of the readings.** -/
theorem read_correct_eventually (hg : BeadGood ζ) (X : XDPKind) (q side : Bool) {p : ℕ → ℕ}
    (hqg : qGeod q X ζ 0 = some p) {x : LocalMap}
    (hx : ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0) = some x) (r : ℕ) :
    ∃ s0 : ℕ, ∀ s, s0 ≤ s → ∀ c, gRead side r (sideMapZ side q X s ζ) = some c → c = x.1 r := by
  obtain ⟨m0, -, hc0⟩ := exists_cut_ge hg 0
  obtain ⟨BP0⟩ := BeadPiece.exists hg X q side hc0
  have hp0 : BP0.p = p := Option.some.inj (BP0.hqg.symm.trans hqg)
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  have h0 : edgeEnd ζ (p 0) false = some 0 := by
    have := BP0.edgeEnd_p0 hg hc0
    rwa [hp0] at this
  obtain ⟨x', hx', hspec⟩ := ballOfSub_spec hg _ hD h0
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨M1, hM1⟩ := hspec r
  obtain ⟨Mr, hMr⟩ := gball_cutInt hg r
  obtain ⟨M00, hM00⟩ := gball_cutInt hg 0
  obtain ⟨Mc, hMc⟩ := ball_stage_const hg r
  obtain ⟨m, hmge, hc⟩ := exists_cut_ge hg (max (max M1 Mr) (max M00 Mc))
  have hmM1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmge
  have hmMr : Mr ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmge
  have hmM00 : M00 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmge
  have hmMc : Mc ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmge
  obtain ⟨BP⟩ := BeadPiece.exists hg X q side hc
  have hpp : BP.p = p := Option.some.inj (BP.hqg.symm.trans hqg)
  subst hpp
  have hEm := E_length_at_cut hg.1 hc.1
  have hp0lt := BP.p0_lt hg hc
  have h2m : 2 * BP.p 0 < 2 * (stageN ζ m).E.length := by omega
  have hcI : cutInt ζ m 0 := hM00 m hc hmM00 0 rfl
  refine ⟨bdyLen ζ m side, fun s hs c hread => ?_⟩
  obtain ⟨N1, M1', hM1', ho1⟩ := gRead_rep hread
  have hZ := sideMapZ_eq_ofRel X q side s hqg
  rw [hZ] at ho1 hread
  obtain ⟨N0, M0, hM0, ⟨e0, he0, hev⟩, hmk⟩ := ofRel_some ho1
  have ho0 : MapWM.ofRel (fun _ M => ∃ e0, markEdgeZ ζ side = some e0 ∧
      ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side BP.p s) ∅
        (2 * e0 + (if side then 0 else 1)) M)) = some (MapWM.mk M0 hM0) := by rw [ho1, hmk]
  obtain ⟨k, hK, hkm⟩ := (hev.and (Filter.eventually_ge_atTop m)).exists
  obtain ⟨K3⟩ := hK
  have hp0D1 : BP.p 0 ∈ DsetZ ζ side BP.p s := BP.exh hg hc hs (Or.inl ⟨0, rfl⟩) hp0lt
  have hD1sub : DsetZ ζ side BP.p s ⊆ SideEdgesHalf ζ (Set.range BP.p) side := fun e he => he.1
  obtain ⟨g0, hg0, hQ⟩ := pinned_root hg BP hc hcI hkm hD1sub he0 rfl K3 hp0D1
  have hc1 := gRead_correct side r hread hM0 ho0 hQ
  have hEk := KState.stageN_E_mono ζ hkm
  have hvt0 : (stageN ζ k).vt (2 * BP.p 0) = 0 := by
    rw [vt_stage_old hkm h2m]; exact root_vt hg BP hc
  have hvtm : (stageN ζ m).vt (2 * BP.p 0) = 0 := root_vt hg BP hc
  have A1 := ksubdm_to_ksub K3 g0 hg0
  obtain ⟨Nk, Ak, ⟨Kk⟩⟩ := exists_ksub (KState.good_stageN ζ k) (SideEdgesHalf ζ (Set.range BP.p) side)
    (r0 := 2 * BP.p 0) ⟨by omega, by simpa using hD⟩
  obtain ⟨Nm, Am, ⟨Km⟩⟩ := exists_ksub (KState.good_stageN ζ m) (SideEdgesHalf ζ (Set.range BP.p) side)
    (r0 := 2 * BP.p 0) ⟨h2m, by simpa using hD⟩
  have e1 : ballCls Ak r = ballCls (dmRF M0 g0) r := by
    refine ksub_ball_eq (KState.good_stageN ζ k) (KState.good_stageN ζ k) A1 Kk hD1sub le_rfl r
      (cutInt ζ m) ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (fun _ _ _ => Iff.rfl)
    · intro y hy
      exact hMr m hc hmMr _ (ksub_reach_gball hg A1 hvt0 r y hy)
    · intro y hy hv hyD
      exact ⟨hy, BP.exh hg hc hs hyD (dart_lt_of_cutInt hg hc hy hv)⟩
  have e2 : ballCls Ak r = ballCls Am r := hMc m k hc hmMc hkm _ _ hvtm Km Kk
  have e3 : ballCls Am r = x.1 r := hM1 m hc hmM1 _ _ Km
  rw [hc1, ← e1, e2, e3]

end BipolarBusemann.Internal.Quadrant

end
