module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaVtx
public import BipolarBusemann.Frozen.Infinite.betaV

/-!
# `β_n^L ∪ β_n` is a simple path (packet B2, S41.2)

Using the acyclicity of `M_{-∞,∞}` (`prop_2_11_limit_properties`), the
vertices `bVtx ξ n k` of `β_n`
and `lVtx ξ n k` of `β_n^L` (both starting at `λ_n^-` for `k = 0`) are pairwise distinct, and
`β_n`, `β_n^L` meet only at `λ_n^-` (`bVtx_lVtx_eq`).  Consequently the edges of `β_n` are pairwise
distinct, those of `β_n^L` are pairwise distinct and the two edge sets are disjoint.
-/

@[expose] public section

namespace BipolarBusemann

open Relation

/-- One edge of `M_{-∞,∞}` from `v` to `w`. -/
def PStep (ξ : ℤ → Step) (v w : Vtx ξ) : Prop :=
  ∃ t : ℤ, Quot.mk (Glue ξ) (t, false) = v ∧ Quot.mk (Glue ξ) (t, true) = w

/-- `M_{-∞,∞}` has no directed cycle. -/
def PAcyclic (ξ : ℤ → Step) : Prop := ∀ v : Vtx ξ, ¬ TransGen (PStep ξ) v v

theorem pAcyclic_of_paths (ξ : ℤ → Step) (h : ∀ (v : Vtx ξ) (p : Quiver.Path v v), p.length = 0) :
    PAcyclic ξ := by
  have key : ∀ v w : Vtx ξ, TransGen (PStep ξ) v w → ∃ p : Quiver.Path v w, 0 < p.length := by
    intro v w hvw
    induction hvw with
    | single hb =>
      obtain ⟨t, h1, h2⟩ := hb
      exact ⟨Quiver.Path.nil.cons ⟨t, h1, h2⟩, by simp⟩
    | tail _ hb ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨t, h1, h2⟩ := hb
      exact ⟨p.cons ⟨t, h1, h2⟩, by simp⟩
  intro v hv
  obtain ⟨p, hp⟩ := key v v hv
  exact absurd (h v p) (by omega)

theorem leftPathPlane_succ_right (ξ : ℤ → Step) (m : ℕ) (p : ℤ × Bool) :
    leftPathPlane ξ (m + 1) p = (leftPathPlane ξ m p).bind fun t => leftOutPlane ξ t true := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    show ((leftOutPlane ξ p.1 p.2).bind fun t => leftPathPlane ξ (m + 1) (t, true)) =
      (((leftOutPlane ξ p.1 p.2).bind fun t => leftPathPlane ξ m (t, true)).bind
        fun t => leftOutPlane ξ t true)
    rw [Option.bind_assoc]
    congr 1
    funext t
    exact ih (t, true)

theorem betaV_zero (ξ : ℤ → Step) (n : ℤ) : betaV ξ n (Nat.succPNat 0) = leftOutPlane ξ n false := rfl

theorem betaV_succ (ξ : ℤ → Step) (n : ℤ) (k : ℕ) :
    betaV ξ n (Nat.succPNat (k + 1)) =
      (betaV ξ n (Nat.succPNat k)).bind fun t => leftOutPlane ξ t true := by
  unfold betaV
  simp only [Nat.succPNat_coe]
  exact leftPathPlane_succ_right ξ k (n, false)

theorem betaL_zero (ξ : ℤ → Step) (n : ℤ) : betaL ξ n (Nat.succPNat 0) = leftInPlane ξ n false := rfl

theorem betaL_succ' (ξ : ℤ → Step) (n : ℤ) (k : ℕ) :
    betaL ξ n (Nat.succPNat (k + 1)) =
      (betaL ξ n (Nat.succPNat k)).bind fun t => leftInPlane ξ t false := by
  have := betaL_succ ξ n (Nat.succPNat k)
  have e : Nat.succPNat k + 1 = Nat.succPNat (k + 1) := PNat.eq (by simp)
  rwa [e] at this

/-- The `k`-th vertex of `β_n` (`k = 0` is `λ_n^-`, `k ≥ 1` is the head of `β_n(k)`). -/
noncomputable def bVtx (ξ : ℤ → Step) (n : ℤ) : ℕ → Option (Vtx ξ)
  | 0 => some (Quot.mk (Glue ξ) (n, false))
  | k + 1 => (betaV ξ n (Nat.succPNat k)).map fun t => Quot.mk (Glue ξ) (t, true)

/-- The `k`-th vertex of `β_n^L` going backwards from `λ_n^-` (`k = 0`; `k ≥ 1` is the tail of
`β_n^L(k)`). -/
noncomputable def lVtx (ξ : ℤ → Step) (n : ℤ) : ℕ → Option (Vtx ξ)
  | 0 => some (Quot.mk (Glue ξ) (n, false))
  | k + 1 => (betaL ξ n (Nat.succPNat k)).map fun t => Quot.mk (Glue ξ) (t, false)

theorem bVtx_of {ξ : ℤ → Step} {n : ℤ} {k : ℕ} {t : ℤ} (h : betaV ξ n (Nat.succPNat k) = some t) :
    bVtx ξ n (k + 1) = some (Quot.mk (Glue ξ) (t, true)) := by
  change Option.map _ (betaV ξ n (Nat.succPNat k)) = _
  rw [h]; rfl

theorem lVtx_of {ξ : ℤ → Step} {n : ℤ} {k : ℕ} {t : ℤ} (h : betaL ξ n (Nat.succPNat k) = some t) :
    lVtx ξ n (k + 1) = some (Quot.mk (Glue ξ) (t, false)) := by
  change Option.map _ (betaL ξ n (Nat.succPNat k)) = _
  rw [h]; rfl

theorem bVtx_step (ξ : ℤ → Step) (n : ℤ) {k : ℕ} {y : Vtx ξ} (h : bVtx ξ n (k + 1) = some y) :
    ∃ x, bVtx ξ n k = some x ∧ PStep ξ x y := by
  have h' : (betaV ξ n (Nat.succPNat k)).map (fun t => Quot.mk (Glue ξ) (t, true)) = some y := h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h'
  cases k with
  | zero =>
    exact ⟨_, rfl, t, leftOutPlane_vtx ht, rfl⟩
  | succ k =>
    rw [betaV_succ] at ht
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp ht
    refine ⟨Quot.mk (Glue ξ) (t0, true), ?_, t, leftOutPlane_vtx ht1, rfl⟩
    exact bVtx_of ht0

theorem bVtx_trans {ξ : ℤ → Step} {n : ℤ} {k k' : ℕ} (hk : k < k') {x y : Vtx ξ}
    (hx : bVtx ξ n k = some x) (hy : bVtx ξ n k' = some y) : TransGen (PStep ξ) x y := by
  induction k', hk using Nat.le_induction generalizing y with
  | base =>
    obtain ⟨x', hx', hs⟩ := bVtx_step ξ n hy
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact TransGen.single hs
  | succ k' hk ih =>
    obtain ⟨x', hx', hs⟩ := bVtx_step ξ n hy
    exact (ih hx').tail hs

theorem lVtx_step (ξ : ℤ → Step) (n : ℤ) {k : ℕ} {y : Vtx ξ} (h : lVtx ξ n (k + 1) = some y) :
    ∃ x, lVtx ξ n k = some x ∧ PStep ξ y x := by
  have h' : (betaL ξ n (Nat.succPNat k)).map (fun t => Quot.mk (Glue ξ) (t, false)) = some y := h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h'
  cases k with
  | zero =>
    exact ⟨_, rfl, t, rfl, leftInPlane_vtx ht⟩
  | succ k =>
    rw [betaL_succ'] at ht
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp ht
    refine ⟨Quot.mk (Glue ξ) (t0, false), ?_, t, rfl, leftInPlane_vtx ht1⟩
    exact lVtx_of ht0

theorem lVtx_trans {ξ : ℤ → Step} {n : ℤ} {k k' : ℕ} (hk : k < k') {x y : Vtx ξ}
    (hx : lVtx ξ n k = some x) (hy : lVtx ξ n k' = some y) : TransGen (PStep ξ) y x := by
  induction k', hk using Nat.le_induction generalizing y with
  | base =>
    obtain ⟨x', hx', hs⟩ := lVtx_step ξ n hy
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact TransGen.single hs
  | succ k' hk ih =>
    obtain ⟨x', hx', hs⟩ := lVtx_step ξ n hy
    exact TransGen.head hs (ih hx')

theorem bVtx_inj {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {i j : ℕ} {x : Vtx ξ}
    (hi : bVtx ξ n i = some x) (hj : bVtx ξ n j = some x) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hA x (bVtx_trans h hi hj)
  · exact hA x (bVtx_trans h hj hi)

theorem lVtx_inj {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {i j : ℕ} {x : Vtx ξ}
    (hi : lVtx ξ n i = some x) (hj : lVtx ξ n j = some x) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hA x (lVtx_trans h hi hj)
  · exact hA x (lVtx_trans h hj hi)

/-- `β_n` and `β_n^L` meet only at `λ_n^-`. -/
theorem bVtx_lVtx_eq {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {i j : ℕ} {x : Vtx ξ}
    (hi : bVtx ξ n i = some x) (hj : lVtx ξ n j = some x) : i = 0 ∧ j = 0 := by
  have h0 : bVtx ξ n 0 = some (Quot.mk (Glue ξ) (n, false)) := rfl
  have l0 : lVtx ξ n 0 = some (Quot.mk (Glue ξ) (n, false)) := rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h0] at hi
    obtain rfl := Option.some.inj hi
    refine ⟨rfl, ?_⟩
    by_contra hj0
    exact hA _ (lVtx_trans (Nat.pos_of_ne_zero hj0) l0 hj)
  · exfalso
    have h1 := bVtx_trans hi0 h0 hi
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [l0] at hj
      obtain rfl := Option.some.inj hj
      exact hA _ h1
    · exact hA _ (h1.trans (lVtx_trans hj0 l0 hj))

theorem betaV_inj {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {k k' : ℕ} {t : ℤ}
    (h : betaV ξ n (Nat.succPNat k) = some t) (h' : betaV ξ n (Nat.succPNat k') = some t) : k = k' := by
  have e1 : bVtx ξ n (k + 1) = some (Quot.mk (Glue ξ) (t, true)) := bVtx_of h
  have e2 : bVtx ξ n (k' + 1) = some (Quot.mk (Glue ξ) (t, true)) := bVtx_of h'
  have := bVtx_inj hA e1 e2
  omega

theorem betaL_inj {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {k k' : ℕ} {t : ℤ}
    (h : betaL ξ n (Nat.succPNat k) = some t) (h' : betaL ξ n (Nat.succPNat k') = some t) : k = k' := by
  have e1 : lVtx ξ n (k + 1) = some (Quot.mk (Glue ξ) (t, false)) := lVtx_of h
  have e2 : lVtx ξ n (k' + 1) = some (Quot.mk (Glue ξ) (t, false)) := lVtx_of h'
  have := lVtx_inj hA e1 e2
  omega

theorem bVtx_tail (ξ : ℤ → Step) (n : ℤ) {k : ℕ} {t : ℤ}
    (h : betaV ξ n (Nat.succPNat k) = some t) :
    bVtx ξ n k = some (Quot.mk (Glue ξ) (t, false)) := by
  cases k with
  | zero =>
    have := leftOutPlane_vtx h
    change some _ = some _
    rw [this]
  | succ k =>
    rw [betaV_succ] at h
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
    have := leftOutPlane_vtx ht1
    have e : bVtx ξ n (k + 1) = some (Quot.mk (Glue ξ) (t0, true)) := by exact bVtx_of ht0
    rw [e, this]

/-- The edge sets of `β_n` and of `β_n^L` are disjoint. -/
theorem betaV_betaL_disjoint {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {k k' : ℕ} {t : ℤ}
    (h : betaV ξ n (Nat.succPNat k) = some t) (h' : betaL ξ n (Nat.succPNat k') = some t) :
    False := by
  have e1 := bVtx_tail ξ n h
  have e2 : lVtx ξ n (k' + 1) = some (Quot.mk (Glue ξ) (t, false)) := lVtx_of h'
  have := (bVtx_lVtx_eq hA e1 e2).2
  omega

end BipolarBusemann

end
