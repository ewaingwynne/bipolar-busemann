module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanParity
public import BipolarBusemann.Internal.Section4.BetaMain
public import BipolarBusemann.Internal.Section4.Lemma42Ring

/-!
# `β_n^L ∪ β_n` as a bi-infinite indexed path (packet B2b, Jordan fact, part 3)

`jEdge ξ n m` (`m ∈ ℤ`) is the edge of `β_n^L ∪ β_n` from `jVtx ξ n m` to `jVtx ξ n (m + 1)`:
`β_n(m + 1)` for `m ≥ 0` and `β_n^L(-m)` for `m < 0`.  The vertices are pairwise distinct
(`jVtx_inj`), the edge set is `betaLSet ∪ betaVSet`.  `jordan_left_link`: the left faces of two
consecutive edges of the path are joined by a chain of face adjacencies crossing edges off the path.
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The vertex number `m` of `β_n^L ∪ β_n` (`m = 0` is `λ_n^-`). -/
noncomputable def jVtx (ξ : ℤ → Step) (n : ℤ) (m : ℤ) : Vtx ξ :=
  if 0 ≤ m then (bVtx ξ n m.toNat).getD (Quot.mk (Glue ξ) (n, false))
  else (lVtx ξ n (-m).toNat).getD (Quot.mk (Glue ξ) (n, false))

/-- The edge number `m` of `β_n^L ∪ β_n`, from `jVtx m` to `jVtx (m+1)`. -/
noncomputable def jEdge (ξ : ℤ → Step) (n : ℤ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (betaV ξ n (Nat.succPNat m.toNat)).getD 0
  else (betaL ξ n (Nat.succPNat ((-m).toNat - 1))).getD 0

theorem lVtx_head {ξ : ℤ → Step} {n : ℤ} {j : ℕ} {t : ℤ}
    (h : betaL ξ n (Nat.succPNat j) = some t) :
    lVtx ξ n j = some (Quot.mk (Glue ξ) (t, true)) := by
  cases j with
  | zero =>
    have := leftInPlane_vtx (show leftInPlane ξ n false = some t from h)
    change some _ = some _
    rw [this]
  | succ j =>
    rw [betaL_succ'] at h
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
    have e := lVtx_of ht0
    rw [e, leftInPlane_vtx ht1]

section
variable {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (n : ℤ)

include hV in
theorem jEdge_nonneg {m : ℤ} (hm : 0 ≤ m) :
    betaV ξ n (Nat.succPNat m.toNat) = some (jEdge ξ n m) := by
  obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat m.toNat)
  simp only [jEdge, if_pos hm, ht]; rfl

include hO in
theorem jEdge_neg {m : ℤ} (hm : m < 0) :
    betaL ξ n (Nat.succPNat ((-m).toNat - 1)) = some (jEdge ξ n m) := by
  obtain ⟨t, ht⟩ := bdy_B4 ξ hO n (Nat.succPNat ((-m).toNat - 1))
  simp only [jEdge, if_neg (not_le.mpr hm), ht]; rfl

include hO hV in
theorem jEdge_tail (m : ℤ) : Quot.mk (Glue ξ) (jEdge ξ n m, false) = jVtx ξ n m := by
  by_cases hm : 0 ≤ m
  · have h := jEdge_nonneg hV n hm
    have := bVtx_tail ξ n h
    simp only [jVtx, if_pos hm, this]; rfl
  · have hm' : m < 0 := not_le.mp hm
    have h := jEdge_neg hO n hm'
    have := lVtx_of h
    have e : (-m).toNat - 1 + 1 = (-m).toNat := by omega
    rw [e] at this
    simp only [jVtx, if_neg hm, this]; rfl

include hO hV in
theorem jEdge_head (m : ℤ) : Quot.mk (Glue ξ) (jEdge ξ n m, true) = jVtx ξ n (m + 1) := by
  by_cases hm : 0 ≤ m
  · have h := jEdge_nonneg hV n hm
    have := bVtx_of h
    have e : m.toNat + 1 = (m + 1).toNat := by omega
    rw [e] at this
    simp only [jVtx, if_pos (show 0 ≤ m + 1 by omega), this]; rfl
  · have hm' : m < 0 := not_le.mp hm
    have h := jEdge_neg hO n hm'
    have := lVtx_head h
    by_cases hm1 : m + 1 < 0
    · have e : (-m).toNat - 1 = (-(m + 1)).toNat := by omega
      rw [e] at this
      simp only [jVtx, if_neg (not_le.mpr hm1), this]; rfl
    · have e0 : m + 1 = 0 := by omega
      have e : (-m).toNat - 1 = 0 := by omega
      rw [e] at this
      simp only [jVtx, e0, le_refl, if_true, Int.toNat_zero]
      have h0 : lVtx ξ n 0 = some (Quot.mk (Glue ξ) (n, false)) := rfl
      rw [this] at h0
      exact Option.some.inj h0

include hO hV in
theorem jVtx_inj (hA : PAcyclic ξ) {m m' : ℤ} (h : jVtx ξ n m = jVtx ξ n m') : m = m' := by
  have hb : ∀ {m : ℤ}, 0 ≤ m → bVtx ξ n m.toNat = some (jVtx ξ n m) := by
    intro m hm
    obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat m.toNat)
    have h1 := bVtx_tail ξ n ht
    simp only [jVtx, if_pos hm, h1]; rfl
  have hl : ∀ {m : ℤ}, m < 0 → lVtx ξ n (-m).toNat = some (jVtx ξ n m) := by
    intro m hm
    have h1 := jEdge_neg hO n hm
    have := lVtx_of h1
    have e : (-m).toNat - 1 + 1 = (-m).toNat := by omega
    rw [e] at this
    have h2 := jEdge_tail hO hV n m
    rw [← h2]; exact this
  by_cases h1 : 0 ≤ m <;> by_cases h2 : 0 ≤ m'
  · have := bVtx_inj hA (hb h1) (h ▸ hb h2); omega
  · have := bVtx_lVtx_eq hA (hb h1) (h ▸ hl (not_le.mp h2)); omega
  · have := bVtx_lVtx_eq hA (h ▸ hb h2) (hl (not_le.mp h1)); omega
  · have := lVtx_inj hA (hl (not_le.mp h1)) (h ▸ hl (not_le.mp h2)); omega

include hO hV in
theorem jEdge_inj (hA : PAcyclic ξ) {m m' : ℤ} (h : jEdge ξ n m = jEdge ξ n m') : m = m' := by
  apply jVtx_inj hO hV n hA
  rw [← jEdge_tail hO hV n m, ← jEdge_tail hO hV n m', h]

include hO hV in
theorem mem_jEdge_range {t : ℤ} :
    t ∈ betaLSet ξ n ∪ betaVSet ξ n ↔ ∃ m, jEdge ξ n m = t := by
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · obtain ⟨j, rfl⟩ := exists_succPNat k
      refine ⟨-((j : ℤ) + 1), ?_⟩
      have h := jEdge_neg hO n (m := -((j : ℤ) + 1)) (by omega)
      have e : (-(-((j : ℤ) + 1))).toNat - 1 = j := by omega
      rw [e] at h
      rw [hk] at h
      exact (Option.some.inj h).symm
    · obtain ⟨j, rfl⟩ := exists_succPNat k
      refine ⟨(j : ℤ), ?_⟩
      have h := jEdge_nonneg hV n (m := (j : ℤ)) (by omega)
      rw [Int.toNat_natCast] at h
      rw [hk] at h
      exact (Option.some.inj h).symm
  · rintro ⟨m, rfl⟩
    by_cases hm : 0 ≤ m
    · exact Or.inr ⟨_, jEdge_nonneg hV n hm⟩
    · exact Or.inl ⟨_, jEdge_neg hO n (not_le.mp hm)⟩

end

end BipolarBusemann

end
