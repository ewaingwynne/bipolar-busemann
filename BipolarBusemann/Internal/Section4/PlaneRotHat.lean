module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotBall
public import BipolarBusemann.Internal.Section4.PlaneSubMain
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.Lemma413Color
public import BipolarBusemann.Internal.Section4.BetaMain
public import BipolarBusemann.Internal.Section4.HalfPlaneVertex
public import BipolarBusemann.Internal.Section4.Prop41LawBall
public import BipolarBusemann.Internal.Section4.ZhatLawShift

/-!
# `hatMap` is the plane sub-map class, given the side-edge dictionary (packet BH3)

`hatMap_eq_planeSubBall_of_link`: for `ζ = shiftSeq ξ n` with `ZlGoodSeq ζ`, if the `S_1`-created edges of
`M_{n,∞}` are the edges `λ_{n+k}` with `n + k ∈ hatEdges ξ n` (the dictionary `hlink`, the content of the BH2
side-edge identification), then the frozen `hatMap ζ` equals `planeSubBall ξ (hatEdges ξ n) ∅ n`.

The proof compares, for every radius `r`, the restriction of the half-plane stage `stageN ζ K` to the edges of
`hatMap` with the restriction of the plane stage `stage ξ a (K + δ)` to the edges of times in `hatEdges ξ n`
(`ballCls_ksub_eq_of_embV`, valid at boundary vertices by the first-return rotation clause).  The comparison
is local: only the edges at vertices frozen at a fixed stage `k₀` enter (`p41_bv_frozen`), and an edge at a
frozen vertex that is missing at stage `K` never becomes an edge of `hatMap`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

theorem planeEdgeTime_eq_some {ξ : ℤ → Step} {a : ℤ} {k e : ℕ} {t : ℤ}
    (h : planeEdgeTime ξ a k e = some t) :
    ∃ i, i ≤ k ∧ lamId (shiftSeq ξ a) i = e ∧ t = a + (i : ℤ) := by
  cases hE : edgeTime (shiftSeq ξ a) k e with
  | none => simp [planeEdgeTime, hE] at h
  | some i =>
    simp [planeEdgeTime, hE] at h
    unfold edgeTime at hE
    refine ⟨i, ?_, ?_, h.symm⟩
    · have := List.mem_of_find?_eq_some hE
      simp only [List.mem_range] at this
      omega
    · have := List.find?_some hE
      simpa using this

/-- An active edge at a frozen vertex is present. -/
theorem frozen_active_present (ζ : ℕ → Step) {k0 K : ℕ} (hK : k0 ≤ K) {v : ℕ}
    (hfz : p41Fz (stageN ζ k0) v) {d : ℕ} (hd : d < 2 * (stageN ζ K).E.length)
    (hvd : (stageN ζ K).vt d = v) (hact : IsActiveEdge ζ (d / 2)) :
    ((stageN ζ K).edge (d / 2)).missing = false := by
  obtain ⟨T, hT⟩ := hact
  by_cases hTK : T ≤ K
  · rw [← hT]
    exact stageN_present ζ hTK (lamId_lt ζ T) (lamId_present ζ T)
  · have hd0 : d < 2 * (stageN ζ k0).E.length := p41_dart_stageN ζ hK hfz hd hvd
    have he0 : d / 2 < (stageN ζ k0).E.length := by omega
    have hend : p41End (stageN ζ k0) (d / 2) v := by
      have h1 := stageN_edge_ends ζ hK he0
      unfold p41End
      rw [← hvd] at *
      unfold KState.vt
      by_cases h2 : d % 2 = 0
      · left; simp only [h2, ite_true]; exact h1.1.symm
      · right; simp only [h2, ite_false]; exact h1.2.symm
    have hT' : k0 ≤ T := by omega
    have f1 := p41_flag_stageN ζ hT' hfz he0 hend
    have f2 := p41_flag_stageN ζ hK hfz he0 hend
    rw [f2, ← f1, ← hT]
    exact lamId_present ζ T

/-- The edges of `hatEdges ξ n` seen in the stage `stage ξ a (δ + K)`: the edges `λ_{a + δ + j}`, `j ≤ K`. -/
theorem mem_hatDP {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) {K e' : ℕ} :
    (∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e' = some t) ↔
      ∃ j, j ≤ K ∧ lamId (shiftSeq ξ a) ((n - a).toNat + j) = e' ∧ n + (j : ℤ) ∈ hatEdges ξ n := by
  have hδ : (((n - a).toNat : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨i, hi, hl, rfl⟩ := planeEdgeTime_eq_some h
    have hnt := ht.1
    obtain ⟨j, rfl⟩ : ∃ j, i = (n - a).toNat + j := ⟨i - (n - a).toNat, by omega⟩
    refine ⟨j, by omega, hl, ?_⟩
    have : a + (((n - a).toNat + j : ℕ) : ℤ) = n + j := by push_cast; omega
    rw [this] at ht
    exact ht
  · rintro ⟨j, hj, hl, hm⟩
    refine ⟨n + j, hm, ?_⟩
    rw [← hl, planeEdgeTime_lamId ξ a (show (n - a).toNat + j ≤ (n - a).toNat + K by omega)]
    congr 1
    push_cast; omega

theorem edgeEnd_lam_zero (ζ : ℕ → Step) : edgeEnd ζ (lamId ζ 0) false = some 0 := by
  have hl : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
  rw [hl]
  have he : (0 : ℕ) < (stageN ζ 0).E.length := by simp [stageN, KState.init]
  rw [edgeEnd_tail_eq ζ he]
  have := endId_zero_false ζ
  simp [endId, stageN, KState.init, KState.active, KState.edge]

/-- The balls of the restriction of the half-plane stage to the edges of `hatMap` and of the plane stage to the
edges of times in `hatEdges ξ n` agree, for the stages `stageN ζ K`, `K ≥ k₀`, and `stage ξ a (δ + K)`. -/
theorem hat_ball_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ n) K) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} ∅
      (2 * lamId (shiftSeq ξ n) 0) A)
    (KA' : KSub (stage ξ a ((n - a).toNat + K))
      {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} ∅
      (2 * lamId (shiftSeq ξ a) (n - a).toNat) A') :
    ballCls A' r = ballCls A r := by
  classical
  set ζ := shiftSeq ξ n with hζdef
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have hζ : ∀ i, ζ' (δ + i) = ζ i := fun i => shiftSeq_shift ξ ha i
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') δ hζ K
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hq : QExtra (stageN ζ K) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hE := hatEdges_eq_S1c hG.1 hG.2
  have hlam0 : π (lamId ζ 0) = lamId ζ' δ := by
    have := hlam 0 (Nat.zero_le _)
    simpa using this
  have hroot : 2 * lamId ζ' δ = pD π (2 * lamId ζ 0) := by rw [pD_fwd, hlam0]
  have h0 := edgeEnd_lam_zero ζ
  have h0vt : (stageN ζ K).vt (2 * lamId ζ 0) = 0 := by
    have he : lamId ζ 0 < (stageN ζ K).E.length := lamId_lt_ext ζ (Nat.zero_le K)
    have := edgeEnd_tail_eq ζ he
    rw [h0] at this
    rw [vt_fwd]; exact (Option.some.inj this).symm
  have hV' : ∀ x ∈ A.Reach r, p41Fz (stageN ζ k0) ((stageN ζ K).vt (KA.e x).1) := by
    intro x hx
    exact hk0 _ (p41_ksub_reach_bv KA h0vt r x hx)
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · -- the edge sets correspond at the frozen vertices
    intro e he ⟨d, hd, hde, hVd⟩
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK, rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK]
      have h2 : lamId ζ' (δ + i) ∈
          {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a (δ + K) e = some t} ↔ n + (i : ℤ) ∈ hatEdges ξ n := by
        refine (mem_hatDP ha (K := K) (e' := lamId ζ' (δ + i))).trans ⟨?_, fun hm => ⟨i, hiK, rfl, hm⟩⟩
        rintro ⟨j, -, hj, hm⟩
        have := lamId_inj ζ' hj
        have hji : j = i := by omega
        rw [← hji]; exact hm
      have h1 : lamId ζ i ∈ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} ↔
          S1c ζ (lamId ζ i) := by
        rw [hE]; rfl
      rw [h1, hlink i]
      exact h2.symm
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      have hn1 : e ∉ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} := by
        intro hmem
        have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hmem.1)
        rw [hde] at this
        rw [this] at hmiss; simp at hmiss
      have hn2 : π e ∉ {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a (δ + K) e = some t} := by
        intro hmem
        obtain ⟨j, hj, hjl, -⟩ := (mem_hatDP ha).1 hmem
        have hl1 := hlam j hj
        have hjlt : lamId ζ j < (stageN ζ K).E.length := lamId_lt_ext ζ hj
        have heq : e = lamId ζ j := hV.einj e (lamId ζ j) he hjlt (by rw [hl1, hjl])
        rw [heq] at hmiss
        have hp := stageN_present ζ hj (lamId_lt ζ j) (lamId_present ζ j)
        rw [hp] at hmiss; simp at hmiss
      exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
  · intro e' he' hmem _
    obtain ⟨j, hj, hjl, -⟩ := (mem_hatDP ha).1 hmem
    exact ⟨lamId ζ j, lamId_lt_ext ζ hj, by rw [hlam j hj, hjl]⟩
  · intro e he hmem ⟨d, hd, hde, hVd⟩
    have hpr : ((stageN ζ K).edge e).missing = false := by
      have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hmem.1)
      rwa [hde] at this
    have hpS : ((stageN ζ' (δ + K)).edge (π e)).missing = false := hV.emb.pres e he hpr
    have c1 : ¬ ((stageN ζ K).E[e]?.map ERec.missing = some true) := by
      have := edge_missing_iff (s := stageN ζ K) (d := 2 * e) (by omega)
      have e2 : 2 * e / 2 = e := by omega
      rw [e2] at this
      rw [this, hpr]; simp
    have c2 : ¬ ((stageN ζ' (δ + K)).E[π e]?.map ERec.missing = some true) := by
      have hl := hV.emb.lt e he
      have := edge_missing_iff (s := stageN ζ' (δ + K)) (d := 2 * π e) (by omega)
      have e2 : 2 * π e / 2 = π e := by omega
      rw [e2] at this
      rw [this, hpS]; simp
    exact ⟨fun h => absurd (h.resolve_left (by simp)) c1, fun h => absurd (h.resolve_left (by simp)) c2⟩

theorem S1c_lam_zero {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : S1c ζ (lamId ζ 0) := by
  have := (blockH_zero hL).1
  rw [NRk_zero] at this
  exact this

theorem hat_isBall_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ n) K) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} ∅
      (2 * lamId (shiftSeq ξ n) 0) c ↔
    IsBallAtSub r (stage ξ a ((n - a).toNat + K))
      {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} ∅
      (2 * lamId (shiftSeq ξ a) (n - a).toNat) c := by
  classical
  have hE := hatEdges_eq_S1c hG.1 hG.2
  have hroot1 : 2 * lamId (shiftSeq ξ n) 0 < 2 * (stageN (shiftSeq ξ n) K).E.length ∧
      2 * lamId (shiftSeq ξ n) 0 / 2 ∈ {e | IsActiveEdge (shiftSeq ξ n) e ∧
        e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} := by
    refine ⟨by have := lamId_lt_ext (shiftSeq ξ n) (Nat.zero_le K); omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have : lamId (shiftSeq ξ n) 0 ∈ {e | S1c (shiftSeq ξ n) e} := S1c_lam_zero hG.1
    rw [← hE] at this
    exact this
  have hroot2 : 2 * lamId (shiftSeq ξ a) (n - a).toNat < 2 * (stage ξ a ((n - a).toNat + K)).E.length ∧
      2 * lamId (shiftSeq ξ a) (n - a).toNat / 2 ∈
        {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} := by
    refine ⟨?_, ?_⟩
    · have := lamId_lt_ext (shiftSeq ξ a) (show (n - a).toNat ≤ (n - a).toNat + K by omega)
      change 2 * _ < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length
      omega
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      refine (mem_hatDP ha (K := K)).2 ⟨0, Nat.zero_le _, by simp, ?_⟩
      have := (hlink 0).1 (S1c_lam_zero hG.1)
      simpa using this
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc⟩
    obtain ⟨N', A', ⟨KA'⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ a) _) _ ∅ hroot2
    exact ⟨N', A', ⟨KA'⟩, by rw [hat_ball_pair ha hG hlink r hk0 hK KA KA']; exact hc⟩
  · rintro ⟨N', A', ⟨KA'⟩, hc⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ n) K) _ ∅ hroot1
    exact ⟨N, A, ⟨KA⟩, by rw [← hat_ball_pair ha hG hlink r hk0 hK KA KA']; exact hc⟩

/-- **`hatMap` is the plane sub-map class, given the dictionary `hlink`.**  (Conditional helper: the
dictionary `hlink` is the identification of the `S_1`-created edges of `M_{n,∞}` with `hatEdges ξ n`.) -/
theorem hatMap_eq_planeSubBall_of_link {ξ : ℤ → Step} {n : ℤ} (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n) :
    hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n := by
  classical
  unfold hatMap planeSubBall ballOfSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨k0, hk0⟩ := p41_bv_frozen hG.1 hG.2 {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r
  have hX : ∀ (a : ℤ) (k : ℕ), {e | ∃ t ∈ (∅ : Set ℤ), planeEdgeTime ξ a k e = some t} = ∅ := by
    intro a k; ext e; simp
  simp only [hX]
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot n] with a ha
    filter_upwards [Filter.eventually_ge_atTop ((n - a).toNat + max K1 k0)] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (n - a).toNat + K := ⟨k - (n - a).toNat, by omega⟩
    have hKk : max K1 k0 ≤ K := by omega
    exact (hat_isBall_pair ha hG hlink r hk0 (le_trans (le_max_right _ _) hKk) c).1
      (hK1 K (le_trans (le_max_left _ _) hKk))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot n).and h).exists
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    refine Filter.eventually_atTop.2 ⟨max k0 k1, fun K hK => ?_⟩
    exact (hat_isBall_pair ha hG hlink r hk0 (le_trans (le_max_left _ _) hK) c).2
      (hk1 _ (by have := le_trans (le_max_right _ _) hK; omega))

end BipolarBusemann.Internal.Section4

end
