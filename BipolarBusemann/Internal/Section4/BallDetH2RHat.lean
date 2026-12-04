module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2RFace
public import BipolarBusemann.Internal.Section4.PlaneRotBall
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen
public import BipolarBusemann.Internal.Section4.Prop41LawBall

/-!
# `h2`, gap 1: `hatMap'` as a flagged restriction of `M_{0,∞}` (packet H2-rest)

Setting of `BallDetH2RFace`: a west time `n`, `ζ₀ = shiftSeq ξ 0`, `ζ' = shiftSeq ξ n`.

* `betaFlags ξ n`: the edges `λ_{n+i}` with `λ'_i ∈ β_n`.
* `primeSub ξ n K π`: the edges of `PrimeEdges ξ n` that are images under `π` of edges of the stage `K` of `M_{n,∞}`.
* `stub_clauses_west`: a lower-left stub of `M_{n,∞}` is in the closed left side of `β_n`, its image is an edge of
  `PrimeEdges ξ n` and a lower-left stub of `M_{0,∞}` (so missing).
* `stage_ball_prime`, `isBall_prime`: the radius-`r` balls of the restrictions agree at every late stage.
  The comparison is `ballCls_ksub_eq_of_embV` (to `primeSub`) followed by `ball_cmp_of_fz` (to `PrimeEdges`).
* `hatMap'_eq_ballOfSub_prime`: **gap 1.**  `hatMap' ζ' = ballOfSub ζ₀ (PrimeEdges ξ n) (betaFlags ξ n) e₀`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation
variable {ξ : ℤ → Step} {n : ℕ}

/-- the flags of the piece `C`: the edges of `β_n`, read in `M_{0,∞}` -/
def betaFlags (ξ : ℤ → Step) (n : ℕ) : Set ℕ :=
  {e | ∃ i, lamId (shiftSeq ξ (n : ℤ)) i ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) ∧
    e = lamId (shiftSeq ξ 0) (n + i)}

/-- the edges of `PrimeEdges ξ n` that are images of the stage `K` of `M_{n,∞}` under `π` -/
def primeSub (ξ : ℤ → Step) (n K : ℕ) (π : ℕ → ℕ) : Set ℕ :=
  {e' | e' ∈ PrimeEdges ξ n ∧ ∃ e, e < (stageN (shiftSeq ξ (n : ℤ)) K).E.length ∧ π e = e'}

/-- the clauses `hD` and `hflag` at a lower-left stub -/
theorem stub_clauses_west (hc : CmpCtx ξ n)
    (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN (shiftSeq ξ (n : ℤ)) t) (stageN (shiftSeq ξ 0) (n + t)) πt ψt ∧
        ∀ e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length, π e = πt e)
    {t x y e : ℕ} (hz : shiftSeq ξ (n : ℤ) t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN (shiftSeq ξ (n : ℤ)) t).E.length ≤ e)
    (h2 : e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length + KState.fm (stageN (shiftSeq ξ (n : ℤ)) t) x) :
    e ∈ SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ∧
    π e ∈ PrimeEdges ξ n ∧ π e ∈ (stageN (shiftSeq ξ 0) (n + K)).LL := by
  have hζ := shiftSeq_west (ξ := ξ) n
  have hz' : shiftSeq ξ 0 (n + t) = Step.face x y := by rw [hζ]; exact hz
  obtain ⟨hfm, hs1, hs2⟩ := stub_image hζ hW hV hlam hcoh hz ht h1 h2
  have hfmpos : 0 < fm (stageN (shiftSeq ξ (n : ℤ)) t) x := by omega
  have hB := hB_of_cmp hc
  have hf := stub_face_left hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ hB hUL hz hfmpos
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_sideEdgesHalf_true]
    exact Or.inr ⟨_, hf, Or.inl (stub_faceSide_false _ hz h1 h2)⟩
  · have := stub_faceSide_false (shiftSeq ξ 0) hz' hs1 hs2
    exact ⟨_, ⟨t + 1, hf, rfl⟩, false, this⟩
  · have hLL : π e ∈ (stageN (shiftSeq ξ 0) (n + t + 1)).LL := by
      rw [stageN_face hz', stepFace_LL]
      exact List.mem_append_left _ (List.mem_map.2 ⟨π e - (stageN (shiftSeq ξ 0) (n + t)).E.length,
        List.mem_range.2 (by omega), by omega⟩)
    exact LL_stageN_mono (shiftSeq ξ 0) (show n + t + 1 ≤ n + K by omega) _ hLL

/-- **The ball comparison of `M̂'`, one stage.** -/
theorem stage_ball_prime (hc : CmpCtx ξ n)
    (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j0) false = some 0)
    (hj0 : lamId (shiftSeq ξ (n : ℤ)) j0 ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)))
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ (n : ℤ))
      (SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true) r v →
      p41Fz (stageN (shiftSeq ξ (n : ℤ)) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K) {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN (shiftSeq ξ (n : ℤ)) t) (stageN (shiftSeq ξ 0) (n + t)) πt ψt ∧
        ∀ e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length, π e = πt e)
    {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ (n : ℤ)) K)
      (SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true)
      (betaEdgesHalf (shiftSeq ξ (n : ℤ))) (2 * lamId (shiftSeq ξ (n : ℤ)) j0) A)
    (KA' : KSub (stageN (shiftSeq ξ 0) (n + K)) (primeSub ξ n K π) (betaFlags ξ n)
      (2 * lamId (shiftSeq ξ 0) (n + j0)) A') :
    ballCls A' r = ballCls A r := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = ζ i := shiftSeq_west (ξ := ξ) n
  set D := SideEdgesHalf ζ (betaEdgesHalf ζ) true with hDdef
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
      rw [side_iff_prime hc i]
      exact ⟨fun h => ⟨h, lamId ζ i, lamId_lt_ext ζ hiK, hlam i hiK⟩, fun h => h.1⟩
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stubOf e he hmiss hfz
      obtain ⟨hD, hP, -⟩ := stub_clauses_west hc hW hUL hV hlam hcoh hz htK h1 h2
      exact ⟨fun _ => ⟨hP, e, he, rfl⟩, fun _ => hD⟩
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
      have hB : lamId ζ i ∈ betaEdgesHalf ζ ↔ lamId Z (n + i) ∈ betaFlags ξ n := by
        constructor
        · intro h; exact ⟨i, h, rfl⟩
        · rintro ⟨i', h, hi'⟩
          have := KState.lamId_inj _ hi'
          have hii : i = i' := by omega
          subst hii; exact h
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl (hB.1 h)
        · exact absurd h c1
      · intro h
        rcases h with h | h
        · exact Or.inl (hB.2 h)
        · exact absurd h c2
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stubOf e he hmiss hfz
      obtain ⟨-, hP, hLL⟩ := stub_clauses_west hc hW hUL hV hlam hcoh hz htK h1 h2
      have hltS := hV.emb.lt e he
      have hm := hS.inv.wf.ll _ hLL
      exact ⟨fun _ => Or.inr ((hmissS _ hltS).2 hm), fun _ => Or.inr ((hmissS' e he).2 hmiss)⟩

/-- **The ball of `M̂'` at one stage, as a ball of the restriction of `M_{0,∞}` to `PrimeEdges`.** -/
theorem isBall_prime (hc : CmpCtx ξ n)
    (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j0) false = some 0)
    (hj0 : lamId (shiftSeq ξ (n : ℤ)) j0 ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)))
    {v0 : ℕ} (hv0 : edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j0)) false = some v0)
    (r : ℕ) {k0 kz : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ (n : ℤ))
      (SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true) r v →
      p41Fz (stageN (shiftSeq ξ (n : ℤ)) k0) v)
    (hkz : ∀ v, BVf (shiftSeq ξ 0) (PrimeEdges ξ n) v0 r v → p41Fz (stageN (shiftSeq ξ 0) kz) v)
    {K : ℕ} (hK : k0 ≤ K) (hKz : kz ≤ n + K) (hKj : j0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ (n : ℤ)) K)
      (SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true)
      (betaEdgesHalf (shiftSeq ξ (n : ℤ))) (2 * lamId (shiftSeq ξ (n : ℤ)) j0) c ↔
    IsBallAtSub r (stageN (shiftSeq ξ 0) (n + K)) (PrimeEdges ξ n) (betaFlags ξ n)
      (2 * lamId (shiftSeq ξ 0) (n + j0)) c := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = ζ i := shiftSeq_west (ξ := ξ) n
  obtain ⟨π, ψ, hV, hlam, hcoh⟩ := embV_run_coh hζ K
  have hP0 : lamId Z (n + j0) ∈ PrimeEdges ξ n :=
    (side_iff_prime hc j0).1 (Or.inl hj0)
  have hr1 : 2 * lamId ζ j0 < 2 * (stageN ζ K).E.length ∧
      2 * lamId ζ j0 / 2 ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) true := by
    refine ⟨by have := lamId_lt_ext ζ hKj; omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Or.inl hj0
  have hr2 : 2 * lamId Z (n + j0) < 2 * (stageN Z (n + K)).E.length ∧
      2 * lamId Z (n + j0) / 2 ∈ primeSub ξ n K π := by
    refine ⟨by have := lamId_lt_ext Z (show n + j0 ≤ n + K by omega); omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨hP0, lamId ζ j0, lamId_lt_ext ζ hKj, hlam j0 hKj⟩
  have hr3 : 2 * lamId Z (n + j0) < 2 * (stageN Z (n + K)).E.length ∧
      2 * lamId Z (n + j0) / 2 ∈ PrimeEdges ξ n := by
    refine ⟨hr2.1, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact hP0
  have hsub : primeSub ξ n K π ⊆ PrimeEdges ξ n := fun e he => he.1
  have hroot : lamId Z (n + j0) < (stageN Z (n + K)).E.length := lamId_lt_ext Z (by omega)
  -- the comparison of the restrictions to `primeSub` and to `PrimeEdges`
  have key : ∀ {N N' : ℕ} {A : RFMap N} {A' : RFMap N'},
      KSub (stageN Z (n + K)) (primeSub ξ n K π) (betaFlags ξ n) (2 * lamId Z (n + j0)) A →
      KSub (stageN Z (n + K)) (PrimeEdges ξ n) (betaFlags ξ n) (2 * lamId Z (n + j0)) A' →
      ballCls A' r = ballCls A r := by
    intro N N' A A' K1 K2
    refine ball_cmp_of_fz (ζ := Z) (k0 := kz) (k := n + K) (k' := n + K) hKz le_rfl hkz hsub ?_ hv0 K1 K2
    intro y hy hv hyP
    have hact : IsActiveEdge Z (y / 2) → ((stageN Z (n + K)).edge (y / 2)).missing = false :=
      fun hact => frozen_active_present Z hKz hv hy rfl hact
    have hy' : y < 2 * (stageN Z (n + K)).E.length := hy
    have hlty : y / 2 < (stageN Z (n + K)).E.length := by omega
    obtain ⟨e, he, hee⟩ := prime_edge_image hW hV hlam hyP hlty hact
    exact ⟨hyP, e, he, hee⟩
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc1⟩
    obtain ⟨N1, A1, ⟨KA1⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) (primeSub ξ n K π)
      (betaFlags ξ n) (r0 := 2 * lamId Z (n + j0)) hr2
    obtain ⟨N2, A2, ⟨KA2⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) (PrimeEdges ξ n)
      (betaFlags ξ n) (r0 := 2 * lamId Z (n + j0)) hr3
    refine ⟨N2, A2, ⟨KA2⟩, ?_⟩
    rw [key KA1 KA2, stage_ball_prime hc hW hUL hend hj0 r hk0 hK hKj hV hlam hcoh KA KA1, hc1]
  · rintro ⟨N2, A2, ⟨KA2⟩, hc1⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN ζ K)
      (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ) (r0 := 2 * lamId ζ j0) hr1
    obtain ⟨N1, A1, ⟨KA1⟩⟩ := p41_exists_ksub (good_stageN Z (n + K)) (primeSub ξ n K π)
      (betaFlags ξ n) (r0 := 2 * lamId Z (n + j0)) hr2
    refine ⟨N, A, ⟨KA⟩, ?_⟩
    rw [← stage_ball_prime hc hW hUL hend hj0 r hk0 hK hKj hV hlam hcoh KA KA1, ← key KA1 KA2, hc1]

/-- **Gap 1.  `hatMap'` as a flagged restriction of `M_{0,∞}`.**  At a west time `n`
(`(stageN ζ₀ n).UL.length = 1`, long upper-left lists in the plane), `hatMap' ζ'` is the ball limit of the
restriction of `M_{0,∞}` to `PrimeEdges ξ n`, with the edges of `β_n` flagged missing, rooted at the image
`e₀ = λ_{n + jdict i0}` of the first edge of `β_n`. -/
theorem hatMap'_eq_ballOfSub_prime (hc : CmpCtx ξ n)
    (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hG0 : ZlGoodSeq (shiftSeq ξ 0)) {i0 : ℕ}
    (hroot : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0))) :
    hatMap' (shiftSeq ξ (n : ℤ)) =
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n) (betaFlags ξ n)
        (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζdef
  set Z := shiftSeq ξ 0 with hZdef
  have hζ : ∀ i, Z (n + i) = ζ i := shiftSeq_west (ξ := ξ) n
  set j0 := jdict ζ i0 with hj0def
  have hend : edgeEnd ζ (lamId ζ j0) false = some 0 := by
    have := (leftOutHalf_spec _ hroot).2
    rwa [endId_zero_false] at this
  have hj0 : lamId ζ j0 ∈ betaEdgesHalf ζ := by
    have h1 : leftPathHalf ζ 0 (endId ζ 0 false) = some (bedge ζ 0) := leftPathHalf_bedge hc.hL hc.hR 0
    have h2 : leftOutHalf ζ (endId ζ 0 false) = some (bedge ζ 0) := h1
    rw [hroot] at h2
    exact ⟨0, by rw [h1, ← Option.some.inj h2]⟩
  rw [hatEdgeId_lam]
  have hv0 : edgeEnd Z (lamId Z (n + j0)) false = some (endId Z (n + j0) false) :=
    edgeEnd_lam_false Z (n + j0)
  unfold hatMap'
  rw [hroot, Option.bind_some]
  unfold ballOfSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨kv, -, hkv⟩ := root_vertex_lt hv0
  obtain ⟨k0, hk0⟩ := p41_bv_frozen hc.hL hc.hR
    (SideEdgesHalf ζ (betaEdgesHalf ζ) true) r
  obtain ⟨kz, hkz⟩ := bvf_frozen hG0.1 hG0.2 (PrimeEdges ξ n) hkv r
  have key : ∀ K, max (max k0 j0) (max kz 0) ≤ K →
      (IsBallAtSub r (stageN ζ K) (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ)
        (2 * lamId ζ j0) c ↔
      IsBallAtSub r (stageN Z (n + K)) (PrimeEdges ξ n) (betaFlags ξ n) (2 * lamId Z (n + j0)) c) := by
    intro K hK
    exact isBall_prime hc hW hUL hend hj0 hv0 r hk0 hkz (by omega) (by omega) (by omega) c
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
