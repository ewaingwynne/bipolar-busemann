module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1East2

/-!
# `h1`: a restriction of `M_{n,∞}` as a flagged restriction of `M_{0,∞}` at an east time (packet H1B-F)

Generalisation of `BallDetH1East2` (`hatMap'` as a flagged restriction) from the closed left side of `β_n` to a piece
`Dζ` of `M_{n,∞}` (edge ids of `ζ' = shiftSeq ξ n`) containing the closed left side of `β_n`, read in `M_{0,∞}` as a
piece `DZ ⊇ PrimeEdges ξ n` whose other edges are active edges `λ_{n+j}`.  The lower-left stubs of `M_{n,∞}` are sent
to old upper-left edges of `T`, which are present in `M_{0,∞}`; they are flagged in the restriction
(`consumedUL ξ n`).  No edge of `Dζ` is flagged.

* `stage_ball_pieceE`, `isBall_pieceE`: the radius-`r` balls agree at every late stage.
* `ballOfSub_pieceE`: `ballOfSub ζ' Dζ ∅ λ'_{j0} = ballOfSub ζ₀ DZ (consumedUL ξ n) λ_{n + j0}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- the edges of the piece `DZ` that are images of edges of the stage `K` of `M_{n,∞}` -/
def pieceSub (ξ : ℤ → Step) (n K : ℕ) (π : ℕ → ℕ) (DZ : Set ℕ) : Set ℕ :=
  {e' | e' ∈ DZ ∧ ∃ e, e < (stageN (shiftSeq ξ (n : ℤ)) K).E.length ∧ π e = e'}

theorem stage_ball_pieceE (hc : CmpCtx ξ n)
    (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {Dζ DZ : Set ℕ}
    (hDlam : ∀ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ Dζ ↔ lamId (shiftSeq ξ 0) (n + i) ∈ DZ)
    (hDstub : SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ⊆ Dζ)
    (hPZ : PrimeEdges ξ n ⊆ DZ)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j0) false = some 0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ (n : ℤ)) Dζ r v → p41Fz (stageN (shiftSeq ξ (n : ℤ)) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K) {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN (shiftSeq ξ (n : ℤ)) t) (stageN (shiftSeq ξ 0) (n + t)) πt ψt ∧
        ∀ e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length, π e = πt e)
    {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ (n : ℤ)) K) Dζ ∅ (2 * lamId (shiftSeq ξ (n : ℤ)) j0) A)
    (KA' : KSub (stageN (shiftSeq ξ 0) (n + K)) (pieceSub ξ n K π DZ) (consumedUL ξ n)
      (2 * lamId (shiftSeq ξ 0) (n + j0)) A') :
    ballCls A' r = ballCls A r := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = ζ i := shiftSeq_west (ξ := ξ) n
  have hs := good_stageN ζ K
  have hS := good_stageN Z (n + K)
  have hq : QExtra (stageN ζ K) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hroot : 2 * lamId Z (n + j0) = pD π (2 * lamId ζ j0) := by rw [pD_fwd, hlam j0 hKj]
  have h0vt : (stageN ζ K).vt (2 * lamId ζ j0) = 0 := by
    have he : lamId ζ j0 < (stageN ζ K).E.length := lamId_lt_ext ζ hKj
    have := edgeEnd_tail_eq ζ he
    rw [hend] at this
    rw [vt_fwd]; exact (Option.some.inj this).symm
  have hV' : ∀ x ∈ A.Reach r, p41Fz (stageN ζ k0) ((stageN ζ K).vt (KA.e x).1) := by
    intro x hx
    exact hk0 _ (p41_ksub_reach_bv KA h0vt r x hx)
  have hmissS : ∀ e, e < (stageN Z (n + K)).E.length →
      (((stageN Z (n + K)).E[e]?.map ERec.missing) = some true ↔
        ((stageN Z (n + K)).edge e).missing = true) := by
    intro e he
    have := edge_missing_iff (s := stageN Z (n + K)) (d := 2 * e) (by omega)
    have e2 : 2 * e / 2 = e := by omega
    rwa [e2] at this
  have hmissS' : ∀ e, e < (stageN ζ K).E.length →
      (((stageN ζ K).E[e]?.map ERec.missing) = some true ↔
        ((stageN ζ K).edge e).missing = true) := by
    intro e he
    have := edge_missing_iff (s := stageN ζ K) (d := 2 * e) (by omega)
    have e2 : 2 * e / 2 = e := by omega
    rwa [e2] at this
  -- a missing edge at a frozen vertex is a lower-left stub
  have stubOf : ∀ e, e < (stageN ζ K).E.length → ((stageN ζ K).edge e).missing = true →
      (∃ d, d < 2 * (stageN ζ K).E.length ∧ d / 2 = e ∧ p41Fz (stageN ζ k0) ((stageN ζ K).vt d)) →
      ∃ t x y, ζ t = Step.face x y ∧ t + 1 ≤ K ∧ (stageN ζ t).E.length ≤ e ∧
        e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x := by
    intro e he hmiss ⟨d, hd, hde, hVd⟩
    have hna : ¬ IsActiveEdge ζ e := by
      intro hact
      have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hact)
      rw [hde] at this
      rw [this] at hmiss; simp at hmiss
    obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stub_data hc.hR he hna
    exact ⟨t, x, y, hz, htK, h1, h2⟩
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · -- the edge sets correspond at the frozen vertices
    intro e he hfz
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK, rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK]
      exact ⟨fun h => ⟨(hDlam i).1 h, lamId ζ i, lamId_lt_ext ζ hiK, hlam i hiK⟩,
        fun h => (hDlam i).2 h.1⟩
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stubOf e he hmiss hfz
      obtain ⟨hD, hP⟩ := stub_prime_east hc hUL hV hlam hcoh hz htK h1 h2
      exact ⟨fun _ => ⟨hPZ hP, e, he, rfl⟩, fun _ => hDstub hD⟩
  · intro e' he' hmem _
    obtain ⟨-, e, he, rfl⟩ := hmem
    exact ⟨e, he, rfl⟩
  · intro e he hmemD hfz
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK, rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK]
      have hpS : ((stageN Z (n + K)).edge (lamId Z (n + i))).missing = false := by
        have := hV.emb.pres (lamId ζ i) he hpres
        rwa [hlam i hiK] at this
      have c1 : ¬ ((stageN ζ K).E[lamId ζ i]?.map ERec.missing = some true) := by
        rw [hmissS' _ he, hpres]; simp
      have hlt : lamId Z (n + i) < (stageN Z (n + K)).E.length := lamId_lt_ext Z (by omega)
      have c2 : ¬ ((stageN Z (n + K)).E[lamId Z (n + i)]?.map ERec.missing = some true) := by
        rw [hmissS _ hlt, hpS]; simp
      constructor
      · rintro (h | h)
        · exact absurd h (Set.notMem_empty _)
        · exact absurd h c1
      · rintro (⟨-, hold, hne⟩ | h)
        · exfalso
          rcases Nat.eq_zero_or_pos i with hi0 | hi1
          · subst hi0; exact hne rfl
          · exact absurd hold (not_lt.2 (lamId_new_east hUR i hi1))
        · exact absurd h c2
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stubOf e he hmiss hfz
      obtain ⟨-, hP⟩ := stub_prime_east hc hUL hV hlam hcoh hz htK h1 h2
      obtain ⟨hdich, -⟩ := stub_image_dich hζ hV hlam hcoh hz htK h1 h2
      have hltS := hV.emb.lt e he
      rcases hdich with ⟨hold, hne⟩ | hLL
      · exact ⟨fun _ => Or.inl ⟨hP, hold, hne⟩, fun _ => Or.inr ((hmissS' e he).2 hmiss)⟩
      · have hm := hS.inv.wf.ll _ hLL
        exact ⟨fun _ => Or.inr ((hmissS _ hltS).2 hm), fun _ => Or.inr ((hmissS' e he).2 hmiss)⟩

/-- **The ball of the piece at one stage of `M_{n,∞}`, as a ball of the flagged restriction of `M_{0,∞}`.** -/
theorem isBall_pieceE (hc : CmpCtx ξ n)
    (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {Dζ DZ : Set ℕ}
    (hDlam : ∀ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ Dζ ↔ lamId (shiftSeq ξ 0) (n + i) ∈ DZ)
    (hDstub : SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ⊆ Dζ)
    (hPZ : PrimeEdges ξ n ⊆ DZ)
    (hDZ : ∀ e ∈ DZ, e ∈ PrimeEdges ξ n ∨ ∃ j, e = lamId (shiftSeq ξ 0) (n + j))
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j0) false = some 0)
    (hj0 : lamId (shiftSeq ξ 0) (n + j0) ∈ DZ)
    {v0 : ℕ} (hv0 : edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j0)) false = some v0)
    (r : ℕ) {k0 kz : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ (n : ℤ)) Dζ r v → p41Fz (stageN (shiftSeq ξ (n : ℤ)) k0) v)
    (hkz : ∀ v, BVf (shiftSeq ξ 0) DZ v0 r v → p41Fz (stageN (shiftSeq ξ 0) kz) v)
    {K : ℕ} (hK : k0 ≤ K) (hKz : kz ≤ n + K) (hKj : j0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ (n : ℤ)) K) Dζ ∅ (2 * lamId (shiftSeq ξ (n : ℤ)) j0) c ↔
    IsBallAtSub r (stageN (shiftSeq ξ 0) (n + K)) DZ (consumedUL ξ n)
      (2 * lamId (shiftSeq ξ 0) (n + j0)) c := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = ζ i := shiftSeq_west (ξ := ξ) n
  obtain ⟨π, ψ, hV, hlam, hcoh⟩ := embV_run_coh hζ K
  have hr1 : 2 * lamId ζ j0 < 2 * (stageN ζ K).E.length ∧ 2 * lamId ζ j0 / 2 ∈ Dζ := by
    refine ⟨by have := lamId_lt_ext ζ hKj; omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact (hDlam j0).2 hj0
  have hr2 : 2 * lamId Z (n + j0) < 2 * (stageN Z (n + K)).E.length ∧
      2 * lamId Z (n + j0) / 2 ∈ pieceSub ξ n K π DZ := by
    refine ⟨by have := lamId_lt_ext Z (show n + j0 ≤ n + K by omega); omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨hj0, lamId ζ j0, lamId_lt_ext ζ hKj, hlam j0 hKj⟩
  have hr3 : 2 * lamId Z (n + j0) < 2 * (stageN Z (n + K)).E.length ∧
      2 * lamId Z (n + j0) / 2 ∈ DZ := by
    refine ⟨hr2.1, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact hj0
  have hsub : pieceSub ξ n K π DZ ⊆ DZ := fun e he => he.1
  -- the comparison of the restrictions to `pieceSub` and to `DZ`
  have key : ∀ {N N' : ℕ} {A : RFMap N} {A' : RFMap N'},
      KSub (stageN Z (n + K)) (pieceSub ξ n K π DZ) (consumedUL ξ n) (2 * lamId Z (n + j0)) A →
      KSub (stageN Z (n + K)) DZ (consumedUL ξ n) (2 * lamId Z (n + j0)) A' →
      ballCls A' r = ballCls A r := by
    intro N N' A A' K1 K2
    refine ball_cmp_of_fz (ζ := Z) (k0 := kz) (k := n + K) (k' := n + K) hKz le_rfl hkz hsub ?_ hv0 K1 K2
    intro y hy hv hyD
    have hact : IsActiveEdge Z (y / 2) → ((stageN Z (n + K)).edge (y / 2)).missing = false :=
      fun hact => frozen_active_present Z hKz hv hy rfl hact
    have hlty : y / 2 < (stageN Z (n + K)).E.length := by omega
    rcases hDZ _ hyD with hyP | ⟨j, hj⟩
    · obtain ⟨e, he, hee⟩ := prime_edge_image_east hUR hV hlam hyP hlty hact
        (not_mem_UL_of_frozen hKz hy hv)
      exact ⟨hyD, e, he, hee⟩
    · have hp := hact ⟨n + j, hj.symm⟩
      obtain ⟨i, hi, hie⟩ := present_is_lam Z (n + K) (y / 2) hlty hp
      rw [hj] at hie
      have hij : i = n + j := KState.lamId_inj _ hie
      have hjK : j ≤ K := by omega
      exact ⟨hyD, lamId ζ j, lamId_lt_ext ζ hjK, by rw [hlam j hjK, hj]⟩
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc1⟩
    obtain ⟨N1, A1, ⟨KA1⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) (pieceSub ξ n K π DZ)
      (consumedUL ξ n) (r0 := 2 * lamId Z (n + j0)) hr2
    obtain ⟨N2, A2, ⟨KA2⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) DZ
      (consumedUL ξ n) (r0 := 2 * lamId Z (n + j0)) hr3
    refine ⟨N2, A2, ⟨KA2⟩, ?_⟩
    rw [key KA1 KA2, stage_ball_pieceE hc hUR hUL hDlam hDstub hPZ hend r hk0 hK hKj hV hlam hcoh KA KA1,
      hc1]
  · rintro ⟨N2, A2, ⟨KA2⟩, hc1⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN ζ K) Dζ ∅ (r0 := 2 * lamId ζ j0) hr1
    obtain ⟨N1, A1, ⟨KA1⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) (pieceSub ξ n K π DZ)
      (consumedUL ξ n) (r0 := 2 * lamId Z (n + j0)) hr2
    refine ⟨N, A, ⟨KA⟩, ?_⟩
    rw [← stage_ball_pieceE hc hUR hUL hDlam hDstub hPZ hend r hk0 hK hKj hV hlam hcoh KA KA1,
      ← key KA1 KA2, hc1]

/-- **A piece of `M_{n,∞}` containing the closed left side of `β_n`, as a flagged restriction of `M_{0,∞}`**, at an
east time `n`: the consumed old upper-left edges are flagged. -/
theorem ballOfSub_pieceE (hc : CmpCtx ξ n)
    (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hG0 : ZlGoodSeq (shiftSeq ξ 0)) {Dζ DZ : Set ℕ}
    (hDlam : ∀ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ Dζ ↔ lamId (shiftSeq ξ 0) (n + i) ∈ DZ)
    (hDstub : SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ⊆ Dζ)
    (hPZ : PrimeEdges ξ n ⊆ DZ)
    (hDZ : ∀ e ∈ DZ, e ∈ PrimeEdges ξ n ∨ ∃ j, e = lamId (shiftSeq ξ 0) (n + j))
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j0) false = some 0)
    (hj0 : lamId (shiftSeq ξ 0) (n + j0) ∈ DZ) :
    ballOfSub (shiftSeq ξ (n : ℤ)) Dζ ∅ (lamId (shiftSeq ξ (n : ℤ)) j0) =
      ballOfSub (shiftSeq ξ 0) DZ (consumedUL ξ n) (lamId (shiftSeq ξ 0) (n + j0)) := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hv0 : edgeEnd Z (lamId Z (n + j0)) false = some (endId Z (n + j0) false) :=
    edgeEnd_lam_false Z (n + j0)
  unfold ballOfSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨kv, -, hkv⟩ := root_vertex_lt hv0
  obtain ⟨k0, hk0⟩ := p41_bv_frozen hc.hL hc.hR Dζ r
  obtain ⟨kz, hkz⟩ := bvf_frozen hG0.1 hG0.2 DZ hkv r
  have key : ∀ K, max (max k0 j0) (max kz 0) ≤ K →
      (IsBallAtSub r (stageN ζ K) Dζ ∅ (2 * lamId ζ j0) c ↔
      IsBallAtSub r (stageN Z (n + K)) DZ (consumedUL ξ n) (2 * lamId Z (n + j0)) c) := by
    intro K hK
    exact isBall_pieceE hc hUR hUL hDlam hDstub hPZ hDZ hend hj0 hv0 r hk0 hkz (by omega) (by omega)
      (by omega) c
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨k2, hk2⟩
    refine ⟨n + max k2 (max (max k0 j0) (max kz 0)), fun k hk => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = n + K := ⟨k - n, by omega⟩
    have hK : max k2 (max (max k0 j0) (max kz 0)) ≤ K := by omega
    exact (key K ((le_max_right _ _).trans hK)).1 (hk2 K ((le_max_left _ _).trans hK))
  · rintro ⟨k2, hk2⟩
    refine ⟨max k2 (max (max k0 j0) (max kz 0)), fun K hK => ?_⟩
    exact (key K ((le_max_right _ _).trans hK)).2 (hk2 (n + K) (by omega))

end BipolarBusemann.Internal.Section4

end
