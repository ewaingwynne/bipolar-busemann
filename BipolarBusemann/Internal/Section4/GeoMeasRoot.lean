module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeFinal
public import BipolarBusemann.Internal.Section4.HLinkMain
public import BipolarBusemann.Internal.Section4.GeoRoot

/-!
# GEOm, part 1: `hatMapL` and its plane form (packet GEOm)

`hatMapL ζ` is `hatMap ζ` re-rooted at the leftmost out-edge of the root vertex of the half-plane.  For
`ζ = shiftSeq ξ n` with first leftmost step `betaV ξ n 1 = some t` the root is `λ_{t-n}`, and the plane
form is `planeSubBall ξ (hatEdges ξ n) ∅ t` (`bh_hatMapL`): the proof of `bh_hatMap` with another root.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

/-- `hatMap` re-rooted at the leftmost out-edge of the root vertex of the half-plane (GEO-4). -/
def hatMapL (ζ : ℕ → Step) : Option LocalMap :=
  (leftOutHalf ζ (endId ζ 0 false)).bind fun e0 =>
    ballOfSub ζ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} ∅ e0

namespace Internal.Section4

open KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

/-- The balls of the restriction of the half-plane stage to the edges of `hatMap` and of the plane stage to the
edges of times in `hatEdges ξ n` agree, when rooted at `λ_{j0}` (`hatMap` is `j0 = 0`). -/
theorem hat_ball_pairJ {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ n) K) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} ∅
      (2 * lamId (shiftSeq ξ n) j0) A)
    (KA' : KSub (stage ξ a ((n - a).toNat + K))
      {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} ∅
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0)) A') :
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
  have hlam0 : π (lamId ζ j0) = lamId ζ' (δ + j0) := hlam j0 hKj
  have hroot : 2 * lamId ζ' (δ + j0) = pD π (2 * lamId ζ j0) := by rw [pD_fwd, hlam0]
  have h0vt : (stageN ζ K).vt (2 * lamId ζ j0) = 0 := by
    have he : lamId ζ j0 < (stageN ζ K).E.length := lamId_lt_ext ζ hKj
    have := edgeEnd_tail_eq ζ he
    rw [hend] at this
    rw [vt_fwd]; exact (Option.some.inj this).symm
  have hV' : ∀ x ∈ A.Reach r, p41Fz (stageN ζ k0) ((stageN ζ K).vt (KA.e x).1) := by
    intro x hx
    exact hk0 _ (p41_ksub_reach_bv KA h0vt r x hx)
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · intro e he ⟨d, hd, hde, hVd⟩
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


theorem hat_isBall_pairJ {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0)
    (hj0 : n + (j0 : ℤ) ∈ hatEdges ξ n)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ n) K) {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} ∅
      (2 * lamId (shiftSeq ξ n) j0) c ↔
    IsBallAtSub r (stage ξ a ((n - a).toNat + K))
      {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} ∅
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0)) c := by
  classical
  have hE := hatEdges_eq_S1c hG.1 hG.2
  have hroot1 : 2 * lamId (shiftSeq ξ n) j0 < 2 * (stageN (shiftSeq ξ n) K).E.length ∧
      2 * lamId (shiftSeq ξ n) j0 / 2 ∈ {e | IsActiveEdge (shiftSeq ξ n) e ∧
        e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} := by
    refine ⟨by have := lamId_lt_ext (shiftSeq ξ n) hKj; omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have : lamId (shiftSeq ξ n) j0 ∈ {e | S1c (shiftSeq ξ n) e} := (hlink j0).2 hj0
    rw [← hE] at this
    exact this
  have hroot2 : 2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0) <
      2 * (stage ξ a ((n - a).toNat + K)).E.length ∧
      2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0) / 2 ∈
        {e | ∃ t ∈ hatEdges ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} := by
    refine ⟨?_, ?_⟩
    · have := lamId_lt_ext (shiftSeq ξ a) (show (n - a).toNat + j0 ≤ (n - a).toNat + K by omega)
      change 2 * _ < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length
      omega
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact (mem_hatDP ha (K := K)).2 ⟨j0, hKj, rfl, hj0⟩
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc⟩
    obtain ⟨N', A', ⟨KA'⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ a) _) _ ∅ hroot2
    exact ⟨N', A', ⟨KA'⟩, by rw [hat_ball_pairJ ha hG hlink hend r hk0 hK hKj KA KA']; exact hc⟩
  · rintro ⟨N', A', ⟨KA'⟩, hc⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ n) K) _ ∅ hroot1
    exact ⟨N, A, ⟨KA⟩, by rw [← hat_ball_pairJ ha hG hlink hend r hk0 hK hKj KA KA']; exact hc⟩

/-- **`hatMapL` is the plane sub-map class rooted at the leftmost out-edge, given the dictionary `hlink`.**
(Conditional helper.) -/
theorem hatMapL_eq_planeSubBall_of_link {ξ : ℤ → Step} {n t : ℤ} (hG : ZlGoodSeq (shiftSeq ξ n))
    (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)
    (hnt : n ≤ t) (ht : t ∈ hatEdges ξ n)
    (hroot : leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) 0 false) =
      some (lamId (shiftSeq ξ n) (t - n).toNat)) :
    hatMapL (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ t := by
  classical
  set j0 : ℕ := (t - n).toNat with hj0def
  have hj0t : n + (j0 : ℤ) = t := by omega
  have hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0 := by
    have := (leftOutHalf_spec _ hroot).2
    rwa [endId_zero_false] at this
  have hjm : n + (j0 : ℤ) ∈ hatEdges ξ n := by rw [hj0t]; exact ht
  unfold hatMapL
  rw [hroot, Option.bind_some]
  unfold ballOfSub planeSubBall
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨k0, hk0⟩ := p41_bv_frozen hG.1 hG.2 {e | IsActiveEdge (shiftSeq ξ n) e ∧
      e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) false} r
  have hX : ∀ (a : ℤ) (k : ℕ), {e | ∃ t ∈ (∅ : Set ℤ), planeEdgeTime ξ a k e = some t} = ∅ := by
    intro a k; ext e; simp
  simp only [hX]
  have hδa : ∀ a : ℤ, a ≤ n → (t - a).toNat = (n - a).toNat + j0 := by
    intro a ha; omega
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot n] with a ha
    filter_upwards [Filter.eventually_ge_atTop ((n - a).toNat + max (max K1 k0) j0)] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (n - a).toNat + K := ⟨k - (n - a).toNat, by omega⟩
    have hKk : max (max K1 k0) j0 ≤ K := by omega
    rw [hδa a ha]
    exact (hat_isBall_pairJ ha hG hlink hend hjm r hk0 (by omega) (by omega) c).1 (hK1 K (by omega))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot n).and h).exists
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    refine Filter.eventually_atTop.2 ⟨max (max k0 k1) j0, fun K hK => ?_⟩
    refine (hat_isBall_pairJ ha hG hlink hend hjm r hk0 (by omega) (by omega) c).2 ?_
    rw [← hδa a ha]
    exact hk1 _ (by omega)

/-- **`bh_hatMapL`**: almost surely, for all `n` and `t` with `β_n(1) = t`, the re-rooted map
`hatMapL (shiftSeq ξ n)` is the plane sub-map class of `hatEdges ξ n` rooted at `λ_t`. -/
theorem bh_hatMapL (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n t : ℤ), betaV ξ n 1 = some t →
    hatMapL (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ t := by
  filter_upwards [hatPrime_ae W, hlink_ae W, section412 W] with ξ hP hl h412 n t ht
  obtain ⟨hO, hV, hA, h213, hG⟩ := hP
  obtain ⟨hnt, hroot⟩ := hatPrime_root hO hV hA (h213 n) (hG n) ht
  refine hatMapL_eq_planeSubBall_of_link (hG n) (hl n) hnt ?_ hroot
  exact ⟨hnt, Or.inl ⟨1, ht⟩⟩

end Internal.Section4

end BipolarBusemann

end
