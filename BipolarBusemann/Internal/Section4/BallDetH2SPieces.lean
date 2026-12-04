module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SChainStage
public import BipolarBusemann.Internal.Section4.BallDetGlueH3

/-!
# `h2`: pieces for the pair construction (packet H2-rest, round 2)

* `exists_restrPartIso_uniform`: equal classes of two restrictions give `RestrPartIso` of every radius between all
  late stages, with thresholds independent of the pair of stages.
* `sideReachId_root'`, `RestrPartIso.reach`: the root is in the radius-`0` reach; a partial isomorphism of radius `R`
  carries the radius-`j` reach, `j ≤ R`, to the radius-`j` reach.
* `shared_index_of_reach`: a chain edge in the radius-`j` reach of a restriction has bounded index
  (`beta_index_bound`).
* `betaE_leftA`, `betaFlags_subset`: the edges of `β_n` are in the closed left side of `q`.
* `hatMap'_eq_betaE`: gap 1 in the form used here: `hatMap' ζ' = ballOfSub ζ₀ (PrimeEdges ξ n) (betaFlags ξ n)
  (betaE ξ n 0)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- equal classes give partial isomorphisms of radius `R` between all late stages, uniformly -/
theorem exists_restrPartIso_uniform {ζ ζ' : ℕ → Step} {D X D' X' : Set ℕ} {e e' : ℕ} {c : LocalMap}
    (h : ballOfSub ζ D X e = some c) (h' : ballOfSub ζ' D' X' e' = some c) (R : ℕ) :
    ∃ k0 k0' : ℕ, ∀ k, k0 ≤ k → ∀ k', k0' ≤ k' → ∃ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ k) (stageN ζ' k') D X D' X' (2 * e) (2 * e') f := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 (ballOfSub_some_spec h R)
  obtain ⟨k0', hk0'⟩ := Filter.eventually_atTop.1 (ballOfSub_some_spec h' R)
  refine ⟨k0, k0', fun k hk k' hk' => ?_⟩
  obtain ⟨N, A, ⟨K⟩, hA⟩ := hk0 k hk
  obtain ⟨N', A', ⟨K'⟩, hA'⟩ := hk0' k' hk'
  exact restrPartIso_of_ksub_ballCls K K' (R := R) (hA'.trans hA.symm)

theorem sideReachId_root' {s : KState} (hs : Good s) {D X : Set ℕ} {ρ : ℕ}
    (h : ρ < 2 * s.E.length ∧ ρ / 2 ∈ D) : SideReachId s D X ρ 0 ρ := by
  obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub hs D X h
  exact SideReachId.root K

/-- the reach of the two restrictions is carried by a partial isomorphism -/
theorem RestrPartIso.reach {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (h : RestrPartIso R s s' D X D' X' ρ ρ' f) {j : ℕ} (hj : j ≤ R) {d : ℕ}
    (hd : SideReachId s D X ρ j d) : SideReachId s' D' X' ρ' j (f d) := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := h
  obtain ⟨x, hx, rfl⟩ := (sideReachId_iff K j d).1 hd
  have hreach := hι.reach_image j hj
  refine ⟨N', A', K', ι x, ?_, hfι x (Or.inl (Reach_mono A hj hx))⟩
  rw [hreach]; exact ⟨x, hx, rfl⟩

theorem shared_index_of_reach (hc : CmpCtx ξ n) {k : ℕ} {D X : Set ℕ} {ρ j d m N : ℕ}
    (hρ : (stageN (shiftSeq ξ 0) k).vt ρ = endId (shiftSeq ξ 0) n false)
    (hN : ∀ m σ, BVf (shiftSeq ξ 0) D (endId (shiftSeq ξ 0) n false) j
      (endId (shiftSeq ξ 0) (n + jbeta ξ n m) σ) → m ≤ N)
    (h : SideReachId (stageN (shiftSeq ξ 0) k) D X ρ j d) (hd : d / 2 = betaE ξ n m) : m ≤ N := by
  obtain ⟨N0, A, K, x0, hx, rfl⟩ := h
  have hv := ksub_reach_bvf K hρ j x0 hx
  have hlt := (K.e x0).2.1
  have hE : betaE ξ n m < (stageN (shiftSeq ξ 0) k).E.length := by omega
  rcases Nat.mod_two_eq_zero_or_one (K.e x0).1 with h0 | h1
  · have : (K.e x0).1 = 2 * betaE ξ n m := by omega
    rw [this, vt_betaE_tail hc hE] at hv
    exact hN m false hv
  · have : (K.e x0).1 = 2 * betaE ξ n m + 1 := by omega
    rw [this, vt_betaE_head hc hE] at hv
    exact hN m true hv

theorem betaE_leftA (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) (m : ℕ) : betaE ξ n m ∈ leftA ξ n q := by
  obtain ⟨i', hi'⟩ := betaE_hat hc m
  have := prime_hat_edge_mem hc hg hq (i := i') (by rw [← hi']; exact betaE_prime hc m)
  exact ⟨_, this, by rw [← hi']⟩

theorem betaFlags_subset (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) :
    betaFlags ξ n ⊆ leftA ξ n q := by
  rintro e ⟨i, hi, rfl⟩
  obtain ⟨m, hm⟩ := hi
  rw [leftPathHalf_bedge hc.hL hc.hR, (jbeta_spec hc m).1] at hm
  have := KState.lamId_inj _ (Option.some.inj hm)
  rw [← this]
  exact betaE_leftA hc hg hq m

/-- **Gap 1 at the first edge of `β_n`.** -/
theorem hatMap'_eq_betaE (hc : CmpCtx ξ n) (hW : (stageN (shiftSeq ξ 0) n).UL.length = 1)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hG0 : ZlGoodSeq (shiftSeq ξ 0)) :
    hatMap' (shiftSeq ξ (n : ℤ)) =
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n) (betaFlags ξ n) (betaE ξ n 0) := by
  obtain ⟨i0, hi0⟩ := betaE_hat hc 0
  have h1 : leftPathHalf (shiftSeq ξ (n : ℤ)) 0 (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := leftPathHalf_bedge hc.hL hc.hR 0
  have h2 : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := h1
  have hjd : jdict (shiftSeq ξ (n : ℤ)) i0 = jbeta ξ n 0 := by
    have : lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i0) =
        lamId (shiftSeq ξ 0) (n + jbeta ξ n 0) := by
      rw [← hatEdgeId_lam, ← hi0]; rfl
    have := KState.lamId_inj _ this
    omega
  have hroot : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0)) := by
    rw [hjd, ← (jbeta_spec hc 0).1]; exact h2
  rw [hatMap'_eq_ballOfSub_prime hc hW hUL hG0 hroot, ← hi0]

end BipolarBusemann.Internal.Section4

end
