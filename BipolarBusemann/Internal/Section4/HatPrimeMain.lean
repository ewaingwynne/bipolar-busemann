module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeBall

/-!
# `bh_hatMap'`, part 5: the almost sure statement, modulo the stub clauses (packet BH4)

`bh_hatMap'_of_stub`: almost surely, if the stub clauses `hS` hold for every `n`, then
`hatMap' (shiftSeq ξ n) = planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n)` for all `n`.
(A conditional helper: `hS` is the identification of the half-plane lower-left stubs with the edges of `β_n^L`.)
The path part, the face part, the root and the flags of the active edges are proved unconditionally in
`HatPrimeFace`, `HatPrimePlane`, `HatPrimeRoot`, `HatPrimeBall`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball

theorem bh_hatMap'_of_stub (W : Weights)
    (hS : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∀ k0 : ℕ, ∃ a0 : ℤ, ∀ a ≤ a0, ∀ K : ℕ, k0 ≤ K →
      (∀ π ψ : ℕ → ℕ,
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
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      hatMap' (shiftSeq ξ n) =
        planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n) := by
  filter_upwards [hatPrime_ae W, bh_beta_ae W, section412 W, hS] with ξ hP hbeta h412 hS n
  obtain ⟨hO, hV, hA, h213, hG⟩ := hP
  obtain ⟨t, ht, hnt⟩ := (h412 n).1 1
  have hVge : ∀ t ∈ betaVSet ξ n, n ≤ t := by
    rintro t' ⟨k, hk⟩
    obtain ⟨t'', ht'', hn''⟩ := (h412 n).1 k
    rw [hk] at ht''
    rw [Option.some.inj ht'']
    exact hn''
  exact hatMap'_eq_planeSubBall_of_stub ht (hG n) (hatPrime_root hO hV hA (h213 n) (hG n) ht)
    (lam_mem_side_true_iff ξ hO hV hA (h213 n) (hG n) (hbeta n)) (hbeta n)
    (fun t ht => betaLSet_lt (h213 n) ht) hVge (fun _ => hS n)

end BipolarBusemann.Internal.Section4

end
