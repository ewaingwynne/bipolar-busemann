module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeStubMain

/-!
# `bh_hatMap'` (packet BH4)

`hatMap'_eq_planeSubBall_of_late_stub` is `hatMap'_eq_planeSubBall_of_stub` with the stub clauses required only for
`K` larger than a bound depending on `a`; `bh_hatMap'` discharges them almost surely with `stub_clauses`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

theorem hatMap'_eq_planeSubBall_of_late_stub {ξ : ℤ → Step} {n : ℤ} {t : ℤ} (ht : betaV ξ n 1 = some t)
    (hG : ZlGoodSeq (shiftSeq ξ n))
    (hroot : n ≤ t ∧ leftOutHalf (shiftSeq ξ n) (endId (shiftSeq ξ n) 0 false) =
      some (lamId (shiftSeq ξ n) (t - n).toNat))
    (hact : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈
        SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔ n + (k : ℤ) ∈ hatEdges' ξ n)
    (hbeta : ∀ k : ℕ, lamId (shiftSeq ξ n) k ∈ betaEdgesHalf (shiftSeq ξ n) ↔
      n + (k : ℤ) ∈ betaVSet ξ n)
    (hL : ∀ t ∈ betaLSet ξ n, t < n) (hVge : ∀ t ∈ betaVSet ξ n, n ≤ t)
    (hstub : ∀ k0 : ℕ, ∃ a0 : ℤ, ∀ a ≤ a0, ∃ K1 : ℕ, ∀ K : ℕ, K1 ≤ K → k0 ≤ K → (∀ π ψ : ℕ → ℕ,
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
  obtain ⟨a0, ha0⟩ := hstub k0
  have hδa : ∀ a : ℤ, a ≤ n → (t - a).toNat = (n - a).toNat + j0 := by
    intro a ha; omega
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot (min n a0)] with a ha
    have han : a ≤ n := le_trans ha (min_le_left _ _)
    obtain ⟨K2, hK2⟩ := ha0 a (le_trans ha (min_le_right _ _))
    filter_upwards [Filter.eventually_ge_atTop ((n - a).toNat + max (max (max K1 k0) j0) K2)] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (n - a).toNat + K := ⟨k - (n - a).toNat, by omega⟩
    have hKk : max (max (max K1 k0) j0) K2 ≤ K := by omega
    rw [hδa a han]
    have hk0K : k0 ≤ K := by omega
    exact (hatP_isBall_pair han hact hbeta hL hVge hend hj0 r hk0 hk0K (by omega)
      (hK2 K (by omega) hk0K) c).1 (hK1 K (by omega))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot (min n a0)).and h).exists
    have han : a ≤ n := le_trans ha (min_le_left _ _)
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    obtain ⟨K2, hK2⟩ := ha0 a (le_trans ha (min_le_right _ _))
    refine Filter.eventually_atTop.2 ⟨max (max (max k0 k1) j0) K2, fun K hK => ?_⟩
    have hKk0 : k0 ≤ K := by omega
    refine (hatP_isBall_pair han hact hbeta hL hVge hend hj0 r hk0 hKk0
      (by omega) (hK2 K (by omega) hKk0) c).2 ?_
    rw [← hδa a han]
    exact hk1 _ (by
      have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
      omega)


/-- **`bh_hatMap'`**: almost surely, for all `n`, the frozen complementary map `hatMap' (shiftSeq ξ n)` is the plane
sub-map class of `hatEdges' ξ n`, with the flags `hatMissing' ξ n`, rooted at `β_n(1)`. -/
theorem bh_hatMap' (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    hatMap' (shiftSeq ξ n) =
      planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n) := by
  filter_upwards [hatPrime_ae W, bh_beta_ae W, section412 W, ae_ul_long W] with ξ hP hbeta h412 hul n
  obtain ⟨hO, hV, hA, h213, hG⟩ := hP
  obtain ⟨t, ht, hnt⟩ := (h412 n).1 1
  have hVge : ∀ t ∈ betaVSet ξ n, n ≤ t := by
    rintro t' ⟨k, hk⟩
    obtain ⟨t'', ht'', hn''⟩ := (h412 n).1 k
    rw [hk] at ht''
    rw [Option.some.inj ht'']
    exact hn''
  exact hatMap'_eq_planeSubBall_of_late_stub ht (hG n) (hatPrime_root hO hV hA (h213 n) (hG n) ht)
    (lam_mem_side_true_iff ξ hO hV hA (h213 n) (hG n) (hbeta n)) (hbeta n)
    (fun t ht => betaLSet_lt (h213 n) ht) hVge
    (fun k0 => stub_clauses hO hV hA (h213 n) (hG n) (hbeta n) (hul n) k0)

end BipolarBusemann.Internal.Section4

end
