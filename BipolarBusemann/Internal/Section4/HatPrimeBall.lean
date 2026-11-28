module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimePlane
public import BipolarBusemann.Internal.Section4.HatPrimeRoot
public import BipolarBusemann.Internal.Section4.PlaneRotHat
public import BipolarBusemann.Internal.Section4.Prop41LawPrime

/-!
# `bh_hatMap'`, part 4: the ball comparison, modulo the stub clauses (packet BH4)

`hatP_ball_pair`: for the stage `stageN ζ K` of `M_{n,∞}` and the plane stage `stage ξ a (δ + K)`, `a ≤ n`,
the balls of the restriction to the closed left side `SideEdgesHalf ζ (betaEdgesHalf ζ) true` with flags
`betaEdgesHalf ζ`, and of the restriction to the edges of times in `hatEdges' ξ n` with flags `hatMissing' ξ n`,
agree, **provided** the clauses `hstub` for the edges that are missing in the half-plane stage (lower-left stubs,
which are the images of the edges of `β_n^L`) hold for the stage embedding.  The clauses for the active
edges (present in the stage) are proved here from the edge dictionary `lam_mem_side_true_iff`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- The edge ids of the stage `stage ξ a k` whose plane time lies in `E`. -/
def hatPrimePlaneSet (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (E : Set ℤ) : Set ℕ :=
  {e | ∃ t ∈ E, planeEdgeTime ξ a k e = some t}

theorem mem_hatPrimePlaneSet_iff {ξ : ℤ → Step} {a : ℤ} {k : ℕ} {E : Set ℤ} {e : ℕ} :
    e ∈ hatPrimePlaneSet ξ a k E ↔ ∃ i, i ≤ k ∧ lamId (shiftSeq ξ a) i = e ∧ a + (i : ℤ) ∈ E := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨i, hi, hl, rfl⟩ := planeEdgeTime_eq_some h
    exact ⟨i, hi, hl, ht⟩
  · rintro ⟨i, hi, rfl, hm⟩
    exact ⟨_, hm, planeEdgeTime_lamId ξ a hi⟩

theorem lam_mem_hatPrimePlaneSet_iff {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) {K j : ℕ} (hj : j ≤ K) {E : Set ℤ} :
    lamId (shiftSeq ξ a) ((n - a).toNat + j) ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) E ↔ n + (j : ℤ) ∈ E := by
  have hδ : (((n - a).toNat : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  rw [mem_hatPrimePlaneSet_iff]
  constructor
  · rintro ⟨i, hi, hl, hm⟩
    have := lamId_inj _ hl
    have h2 : a + (i : ℤ) = n + (j : ℤ) := by omega
    rw [← h2]; exact hm
  · intro hm
    refine ⟨(n - a).toNat + j, by omega, rfl, ?_⟩
    have : a + (((n - a).toNat + j : ℕ) : ℤ) = n + (j : ℤ) := by push_cast; omega
    rw [this]; exact hm

/-- **The ball comparison for the complementary map, modulo the stub clauses.** -/
theorem hatP_ball_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n)
    (hact : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈
        SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔ n + (k : ℤ) ∈ hatEdges' ξ n)
    (hbeta : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈ betaEdgesHalf (shiftSeq ξ n) ↔
      n + (k : ℤ) ∈ betaVSet ξ n)
    (hL : ∀ t ∈ betaLSet ξ n, t < n) (hVge : ∀ t ∈ betaVSet ξ n, n ≤ t)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n)
      (SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true) r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ n) K)
      (SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true)
      (betaEdgesHalf (shiftSeq ξ n)) (2 * lamId (shiftSeq ξ n) j0) A)
    (KA' : KSub (stage ξ a ((n - a).toNat + K)) (hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n))
      (hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n))
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0)) A')
    (hstub : ∀ π ψ : ℕ → ℕ,
      EmbV (stageN (shiftSeq ξ n) K) (stageN (shiftSeq ξ a) ((n - a).toNat + K)) π ψ →
      (∀ t ≤ K, π (lamId (shiftSeq ξ n) t) = lamId (shiftSeq ξ a) ((n - a).toNat + t)) →
      (∀ e, e < (stageN (shiftSeq ξ n) K).E.length →
        ((stageN (shiftSeq ξ n) K).edge e).missing = true →
        (∃ d, d < 2 * (stageN (shiftSeq ξ n) K).E.length ∧ d / 2 = e ∧
          p41Fz (stageN (shiftSeq ξ n) k0) ((stageN (shiftSeq ξ n) K).vt d)) →
        ((e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
            π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n)) ∧
          (e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true →
            (π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n) ∨
              ((stageN (shiftSeq ξ a) ((n - a).toNat + K)).E[π e]?.map ERec.missing) = some true)))) ∧
      (∀ e', e' < (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length →
        e' ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) →
        (∃ d', d' < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length ∧ d' / 2 = e' ∧
          ∃ w, p41Fz (stageN (shiftSeq ξ n) k0) w ∧
            (stageN (shiftSeq ξ a) ((n - a).toNat + K)).vt d' = ψ w) →
        (∃ t ∈ betaLSet ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e' = some t) →
        ∃ e, e < (stageN (shiftSeq ξ n) K).E.length ∧ e' = π e)) :
    ballCls A' r = ballCls A r := by
  classical
  set ζ := shiftSeq ξ n with hζdef
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have hδ : ((δ : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  have hζ : ∀ i, ζ' (δ + i) = ζ i := fun i => shiftSeq_shift ξ ha i
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') δ hζ K
  obtain ⟨hs1, hs2⟩ := hstub π ψ hV hlam
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hq : QExtra (stageN ζ K) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hroot : 2 * lamId ζ' (δ + j0) = pD π (2 * lamId ζ j0) := by rw [pD_fwd, hlam j0 hKj]
  have h0vt : (stageN ζ K).vt (2 * lamId ζ j0) = 0 := by
    have he : lamId ζ j0 < (stageN ζ K).E.length := lamId_lt_ext ζ hKj
    have := edgeEnd_tail_eq ζ he
    rw [hend] at this
    rw [vt_fwd]; exact (Option.some.inj this).symm
  have hV' : ∀ x ∈ A.Reach r, p41Fz (stageN ζ k0) ((stageN ζ K).vt (KA.e x).1) := by
    intro x hx
    exact hk0 _ (p41_ksub_reach_bv KA h0vt r x hx)
  have hmissS : ∀ e, e < (stageN ζ' (δ + K)).E.length →
      (((stageN ζ' (δ + K)).E[e]?.map ERec.missing) = some true ↔
        ((stageN ζ' (δ + K)).edge e).missing = true) := by
    intro e he
    have := edge_missing_iff (s := stageN ζ' (δ + K)) (d := 2 * e) (by omega)
    have e2 : 2 * e / 2 = e := by omega
    rwa [e2] at this
  have hmissS' : ∀ e, e < (stageN ζ K).E.length →
      (((stageN ζ K).E[e]?.map ERec.missing) = some true ↔
        ((stageN ζ K).edge e).missing = true) := by
    intro e he
    have := edge_missing_iff (s := stageN ζ K) (d := 2 * e) (by omega)
    have e2 : 2 * e / 2 = e := by omega
    rwa [e2] at this
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · -- the edge sets correspond at the frozen vertices
    intro e he ⟨d, hd, hde, hVd⟩
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK, rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK, lam_mem_hatPrimePlaneSet_iff ha hiK]
      exact hact i
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      exact (hs1 e he hmiss ⟨d, hd, hde, hVd⟩).1
  · intro e' he' hmem ⟨d', hd', hde', w, hw, hvw⟩
    obtain ⟨i, hi, hl, hmi⟩ := mem_hatPrimePlaneSet_iff.1 hmem
    by_cases hi' : δ ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = δ + j := ⟨i - δ, by omega⟩
      exact ⟨lamId ζ j, lamId_lt_ext ζ (by omega), by rw [hlam j (by omega), hl]⟩
    · have hlt : a + (i : ℤ) < n := by omega
      have hβ : a + (i : ℤ) ∈ betaLSet ξ n := by
        rcases hmi with h | h | ⟨hn, -⟩
        · exact h
        · have := hVge _ h
          omega
        · omega
      exact hs2 e' he' hmem ⟨d', hd', hde', w, hw, hvw⟩
        ⟨a + (i : ℤ), hβ, by rw [← hl]; exact planeEdgeTime_lamId ξ a (by omega)⟩
  · intro e he hmemD ⟨d, hd, hde, hVd⟩
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK, rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK]
      have hpS : ((stageN ζ' (δ + K)).edge (lamId ζ' (δ + i))).missing = false := by
        have := hV.emb.pres (lamId ζ i) he hpres
        rwa [hlam i hiK] at this
      have c1 : ¬ ((stageN ζ K).E[lamId ζ i]?.map ERec.missing = some true) := by
        rw [hmissS' _ he, hpres]; simp
      have hlt : lamId ζ' (δ + i) < (stageN ζ' (δ + K)).E.length := lamId_lt_ext ζ' (by omega)
      have c2 : ¬ ((stageN ζ' (δ + K)).E[lamId ζ' (δ + i)]?.map ERec.missing = some true) := by
        rw [hmissS _ hlt, hpS]; simp
      have hB : lamId ζ i ∈ betaEdgesHalf ζ ↔ lamId ζ' (δ + i) ∈
          hatPrimePlaneSet ξ a (δ + K) (hatMissing' ξ n) := by
        rw [hbeta i, lam_mem_hatPrimePlaneSet_iff ha hiK]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · have := hL _ h
            omega
          · exact h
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
      have h1 := (hs1 e he hmiss ⟨d, hd, hde, hVd⟩).2 hmemD
      have h2 : (stageN ζ K).E[e]?.map ERec.missing = some true := (hmissS' e he).2 hmiss
      exact ⟨fun _ => h1, fun _ => Or.inr h2⟩


theorem hatP_isBall_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n)
    (hact : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈
        SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔ n + (k : ℤ) ∈ hatEdges' ξ n)
    (hbeta : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈ betaEdgesHalf (shiftSeq ξ n) ↔
      n + (k : ℤ) ∈ betaVSet ξ n)
    (hL : ∀ t ∈ betaLSet ξ n, t < n) (hVge : ∀ t ∈ betaVSet ξ n, n ≤ t)
    {j0 : ℕ} (hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0)
    (hj0 : lamId (shiftSeq ξ n) j0 ∈ betaEdgesHalf (shiftSeq ξ n))
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BV (shiftSeq ξ n)
      (SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true) r v →
      p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hKj : j0 ≤ K)
    (hstub : (∀ π ψ : ℕ → ℕ,
      EmbV (stageN (shiftSeq ξ n) K) (stageN (shiftSeq ξ a) ((n - a).toNat + K)) π ψ →
      (∀ t ≤ K, π (lamId (shiftSeq ξ n) t) = lamId (shiftSeq ξ a) ((n - a).toNat + t)) →
      (∀ e, e < (stageN (shiftSeq ξ n) K).E.length →
        ((stageN (shiftSeq ξ n) K).edge e).missing = true →
        (∃ d, d < 2 * (stageN (shiftSeq ξ n) K).E.length ∧ d / 2 = e ∧
          p41Fz (stageN (shiftSeq ξ n) k0) ((stageN (shiftSeq ξ n) K).vt d)) →
        ((e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
            π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n)) ∧
          (e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true →
            (π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n) ∨
              ((stageN (shiftSeq ξ a) ((n - a).toNat + K)).E[π e]?.map ERec.missing) = some true)))) ∧
      (∀ e', e' < (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length →
        e' ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) →
        (∃ d', d' < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length ∧ d' / 2 = e' ∧
          ∃ w, p41Fz (stageN (shiftSeq ξ n) k0) w ∧
            (stageN (shiftSeq ξ a) ((n - a).toNat + K)).vt d' = ψ w) →
        (∃ t ∈ betaLSet ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e' = some t) →
        ∃ e, e < (stageN (shiftSeq ξ n) K).E.length ∧ e' = π e))) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ n) K)
      (SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true) (betaEdgesHalf (shiftSeq ξ n))
      (2 * lamId (shiftSeq ξ n) j0) c ↔
    IsBallAtSub r (stage ξ a ((n - a).toNat + K)) (hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n))
      (hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n))
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0)) c := by
  classical
  have hroot1 : 2 * lamId (shiftSeq ξ n) j0 < 2 * (stageN (shiftSeq ξ n) K).E.length ∧
      2 * lamId (shiftSeq ξ n) j0 / 2 ∈
        SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true := by
    refine ⟨by have := lamId_lt_ext (shiftSeq ξ n) hKj; omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Or.inl hj0
  have hroot2 : 2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0) <
        2 * (stage ξ a ((n - a).toNat + K)).E.length ∧
      2 * lamId (shiftSeq ξ a) ((n - a).toNat + j0) / 2 ∈
        hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) := by
    refine ⟨?_, ?_⟩
    · have := lamId_lt_ext (shiftSeq ξ a) (show (n - a).toNat + j0 ≤ (n - a).toNat + K by omega)
      change 2 * _ < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length
      omega
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact (lam_mem_hatPrimePlaneSet_iff ha hKj).2 ((hact j0).1 (Or.inl hj0))
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc⟩
    obtain ⟨N', A', ⟨KA'⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ a) _) _ _ hroot2
    exact ⟨N', A', ⟨KA'⟩, by
      rw [hatP_ball_pair ha hact hbeta hL hVge hend r hk0 hK hKj KA KA' hstub]; exact hc⟩
  · rintro ⟨N', A', ⟨KA'⟩, hc⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ n) K) _ _ hroot1
    exact ⟨N, A, ⟨KA⟩, by
      rw [← hatP_ball_pair ha hact hbeta hL hVge hend r hk0 hK hKj KA KA' hstub]; exact hc⟩

/-- **`hatMap'` is the plane sub-map class, modulo the stub clauses `hstub`** (conditional helper: the clauses
concern the edges of the half-plane stage that are missing at the frozen vertices, i.e. the lower-left stubs,
which correspond to the edges of `β_n^L`). -/
theorem hatMap'_eq_planeSubBall_of_stub {ξ : ℤ → Step} {n : ℤ} {t : ℤ} (ht : betaV ξ n 1 = some t)
    (hG : ZlGoodSeq (shiftSeq ξ n))
    (hroot : n ≤ t ∧ leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) 0 false) =
      some (lamId (shiftSeq ξ n) (t - n).toNat))
    (hact : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈
        SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔ n + (k : ℤ) ∈ hatEdges' ξ n)
    (hbeta : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈ betaEdgesHalf (shiftSeq ξ n) ↔
      n + (k : ℤ) ∈ betaVSet ξ n)
    (hL : ∀ t ∈ betaLSet ξ n, t < n) (hVge : ∀ t ∈ betaVSet ξ n, n ≤ t)
    (hstub : ∀ r k0 : ℕ, ∃ a0 : ℤ, ∀ a ≤ a0, ∀ K : ℕ, k0 ≤ K → (∀ π ψ : ℕ → ℕ,
      EmbV (stageN (shiftSeq ξ n) K) (stageN (shiftSeq ξ a) ((n - a).toNat + K)) π ψ →
      (∀ t ≤ K, π (lamId (shiftSeq ξ n) t) = lamId (shiftSeq ξ a) ((n - a).toNat + t)) →
      (∀ e, e < (stageN (shiftSeq ξ n) K).E.length →
        ((stageN (shiftSeq ξ n) K).edge e).missing = true →
        (∃ d, d < 2 * (stageN (shiftSeq ξ n) K).E.length ∧ d / 2 = e ∧
          p41Fz (stageN (shiftSeq ξ n) k0) ((stageN (shiftSeq ξ n) K).vt d)) →
        ((e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
            π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n)) ∧
          (e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true →
            (π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n) ∨
              ((stageN (shiftSeq ξ a) ((n - a).toNat + K)).E[π e]?.map ERec.missing) = some true)))) ∧
      (∀ e', e' < (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length →
        e' ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) →
        (∃ d', d' < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length ∧ d' / 2 = e' ∧
          ∃ w, p41Fz (stageN (shiftSeq ξ n) k0) w ∧
            (stageN (shiftSeq ξ a) ((n - a).toNat + K)).vt d' = ψ w) →
        (∃ t ∈ betaLSet ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e' = some t) →
        ∃ e, e < (stageN (shiftSeq ξ n) K).E.length ∧ e' = π e))) :
    hatMap' (shiftSeq ξ n) = planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n) := by
  classical
  obtain ⟨hnt, hroot⟩ := hroot
  set j0 : ℕ := (t - n).toNat with hj0def
  have hend : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) j0) false = some 0 := by
    have := (leftOutHalf_spec _ hroot).2
    rwa [endId_zero_false] at this
  have hj0 : lamId (shiftSeq ξ n) j0 ∈ betaEdgesHalf (shiftSeq ξ n) := by
    have h1 : leftPathHalf (shiftSeq ξ n) 0 (endId (shiftSeq ξ n) 0 false) = some (bedge (shiftSeq ξ n) 0) :=
      leftPathHalf_bedge hG.1 hG.2 0
    have h2 : leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) 0 false) = some (bedge (shiftSeq ξ n) 0) := h1
    rw [hroot] at h2
    exact ⟨0, by rw [h1, ← Option.some.inj h2]⟩
  have hroot' : (betaV ξ n 1).getD n = t := by rw [ht]; rfl
  unfold hatMap'
  rw [hroot, Option.bind_some, hroot']
  unfold ballOfSub planeSubBall
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨k0, hk0⟩ := p41_bv_frozen hG.1 hG.2
    (SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true) r
  obtain ⟨a0, ha0⟩ := hstub r k0
  have hδa : ∀ a : ℤ, a ≤ n → (t - a).toNat = (n - a).toNat + j0 := by
    intro a ha; omega
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot (min n a0)] with a ha
    have han : a ≤ n := le_trans ha (min_le_left _ _)
    filter_upwards [Filter.eventually_ge_atTop ((n - a).toNat + max (max K1 k0) j0)] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (n - a).toNat + K := ⟨k - (n - a).toNat, by omega⟩
    have hKk : max (max K1 k0) j0 ≤ K := by omega
    rw [hδa a han]
    exact (hatP_isBall_pair han hact hbeta hL hVge hend hj0 r hk0
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKk)
      (le_trans (le_max_right _ _) hKk)
      (ha0 a (le_trans ha (min_le_right _ _)) K
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKk)) c).1
      (hK1 K (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKk))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot (min n a0)).and h).exists
    have han : a ≤ n := le_trans ha (min_le_left _ _)
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    refine Filter.eventually_atTop.2 ⟨max (max k0 k1) j0, fun K hK => ?_⟩
    have hKk0 : k0 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    refine (hatP_isBall_pair han hact hbeta hL hVge hend hj0 r hk0 hKk0
      (le_trans (le_max_right _ _) hK)
      (ha0 a (le_trans ha (min_le_right _ _)) K hKk0) c).2 ?_
    rw [← hδa a han]
    exact hk1 _ (by
      have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
      omega)

end BipolarBusemann.Internal.Section4

end
