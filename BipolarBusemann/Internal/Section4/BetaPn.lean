module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaSimple
public import BipolarBusemann.Internal.Boundary.RightOut
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.pathTimes

/-!
# `β_n^R` as a path, and the bi-infinite path `β_n^L ∪ {λ_n} ∪ β_n^R` (packet B2, S41.2)

`rightOutPlane_vtx`, `betaR_succ'` and `pathTimes_next`: the head of every edge of the path
`pathTimes ξ n` is the tail of another edge of `pathTimes ξ n` (so a vertex of the path with an
incoming path edge has an outgoing path edge).
-/

@[expose] public section

namespace BipolarBusemann

open KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

theorem rightOutPlane_vtx {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ}
    (h : rightOutPlane ξ j σ = some t) :
    Quot.mk (Glue ξ) (t, false) = Quot.mk (Glue ξ) (j, σ) := by
  refine planeLim_vtx KState.rightOut false ?_ h
  intro s v e he
  unfold KState.rightOut at he
  split at he
  · rename_i d hd
    simp only [Option.some.injEq] at he
    subst he
    have hmem : d ∈ (s.outDarts v).filter s.isRightOut := by rw [hd]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, hv⟩ := KState.mem_outDarts.mp hmem.1
    have heven : d % 2 = 0 := by
      have := hp; unfold KState.presentFwd at this; simp at this; exact this.1
    refine ⟨by omega, ?_⟩
    have : 2 * (d / 2) + 0 = d := by omega
    simpa [this] using hv
  · simp at he

theorem rightPathPlane_succ_right (ξ : ℤ → Step) (m : ℕ) (p : ℤ × Bool) :
    rightPathPlane ξ (m + 1) p = (rightPathPlane ξ m p).bind fun t => rightOutPlane ξ t true := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    change ((rightOutPlane ξ p.1 p.2).bind fun t => rightPathPlane ξ (m + 1) (t, true)) =
      (((rightOutPlane ξ p.1 p.2).bind fun t => rightPathPlane ξ m (t, true)).bind
        fun t => rightOutPlane ξ t true)
    rw [Option.bind_assoc]
    congr 1
    funext t
    exact ih (t, true)

theorem betaR_succ' (ξ : ℤ → Step) (n : ℤ) (k : ℕ) :
    betaR ξ n (Nat.succPNat (k + 1)) =
      (betaR ξ n (Nat.succPNat k)).bind fun t => rightOutPlane ξ t true := by
  unfold betaR
  simp only [Nat.succPNat_coe]
  exact rightPathPlane_succ_right ξ k (n, true)

theorem betaR_zero (ξ : ℤ → Step) (n : ℤ) : betaR ξ n (Nat.succPNat 0) = rightOutPlane ξ n true := rfl

theorem exists_succPNat (k : ℕ+) : ∃ m : ℕ, k = Nat.succPNat m :=
  ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩

/-- The head of an edge of the path `pathTimes ξ n` is the tail of an edge of the path. -/
theorem pathTimes_next {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {n t : ℤ}
    (ht : t ∈ pathTimes ξ n) :
    ∃ s ∈ pathTimes ξ n, Quot.mk (Glue ξ) (s, false) = Quot.mk (Glue ξ) (t, true) := by
  rcases ht with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨s, hs⟩ := rightOutPlane_isSome hO hV t true
    refine ⟨s, Or.inr (Or.inr ⟨Nat.succPNat 0, by rw [betaR_zero]; exact hs⟩), rightOutPlane_vtx hs⟩
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    cases m with
    | zero =>
      refine ⟨n, Or.inl rfl, ?_⟩
      rw [betaL_zero] at hk
      exact (leftInPlane_vtx hk).symm
    | succ m =>
      rw [betaL_succ'] at hk
      obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp hk
      exact ⟨t0, Or.inr (Or.inl ⟨Nat.succPNat m, ht0⟩), (leftInPlane_vtx ht1).symm⟩
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    obtain ⟨s, hs⟩ := rightOutPlane_isSome hO hV t true
    refine ⟨s, Or.inr (Or.inr ⟨Nat.succPNat (m + 1), ?_⟩), rightOutPlane_vtx hs⟩
    rw [betaR_succ', hk]; exact hs

end BipolarBusemann

end
