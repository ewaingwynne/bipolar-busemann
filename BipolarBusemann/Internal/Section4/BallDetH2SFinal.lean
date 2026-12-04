module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SPair
public import BipolarBusemann.Internal.Section4.Lemma45FinalGlue

/-!
# `h2`: the pointwise determination for clause 2 (packet H2-rest, round 2)

* `H2Good left X ξ`: the almost sure regularity used for clause 2 (`h2good_ae`).
* `h2walk_of_good`: it gives the pointwise data `H2Walk` at every west time and every most-left geodesic;
  `h2walk_nonvacuous`: non-vacuity of `H2Walk` for the real objects.
* `h2_of_good`: **the hypothesis `h2` of `hdet_of_glue_loc` / `lemma45_of_glue_loc`**, for the event `H2Good left X`:
  for walks of the event with the same `hatMap'` and the same `qSideMap` of `M(ẑ)`, the restrictions of `M_{0,∞}` to
  `PrimeEdges ∪ ι '' (closed left side of q)` have equal limits.
* `lemma45_of_glue_h1`: **Lemma 4.5 from `h1` alone** (conditional helper).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- the almost sure regularity used for clause 2 -/
def H2Good (left : Bool) (X : XDPKind) (ξ : ℤ → Step) : Prop :=
  Glue3Good left X ξ ∧
  (∀ (n : ℤ) (L : ℕ), ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) (n - a).toNat).UL.length) ∧
  ZlGoodSeq (shiftSeq ξ 0) ∧
  (∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
    ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
        PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)

theorem h2good_ae (W : Weights) (X : XDPKind) (left : Bool) : ∀ᵐ ξ ∂W.lawZ, H2Good left X ξ := by
  filter_upwards [glue3_ae W X left, ae_ul_long W, ae_goodSeq_all W, ae_sideEdges_left_prime_hat W X left]
    with ξ a b c d
  exact ⟨a, b, c 0, d⟩

theorem h2walk_of_good {left : Bool} {X : XDPKind} {ξ : ℤ → Step} (hξ : H2Good left X ξ) {k : ℤ} {n : ℕ}
    (hk : k ≤ 0) (hkn : tauK (shiftSeq ξ 0) k = some n) {q : ℕ → ℕ}
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) : H2Walk left X ξ n q := by
  obtain ⟨hG3, hUL, hGz, hside⟩ := hξ
  obtain ⟨hP, hJ, hW, -⟩ := glue3_data hG3 hk hkn hq
  obtain ⟨hO, hcmp, hbg, hgeo, huniq, hball, hJ1, hside3⟩ := hG3
  obtain ⟨q', hq'0, hq'Q, hqk⟩ := hgeo k n hkn
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q := by
    have h := huniq k n hkn (endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false)
    rwa [endId_zero_false] at h
  have hqq : q = q' := hex0.unique hq hq'Q
  subst hqq
  refine ⟨hcmp k n hkn, hbg k n hkn, hq.1, hW, hJ, hside k n hk hkn q hq, hP, hUL n, hGz, ?_⟩
  unfold qSideMap
  rw [hq'0]
  simp only [Option.bind_some]
  exact (hball k n hkn q hq true).symm

/-- **Clause 2 (left side) of Lemma 4.5, pointwise: the hypothesis `h2` of `hdet_of_glue_loc`**, for the almost sure
event `H2Good left X`. -/
theorem h2_of_good (left : Bool) (X : XDPKind) :
    ∀ ξ ξ' : ℤ → Step, H2Good left X ξ → H2Good left X ξ' → ∀ (k k' : ℤ) (n n' : ℕ) (q q' : ℕ → ℕ),
      k ≤ 0 → k' ≤ 0 → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n' →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n' : ℤ))) 0 q' →
      hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n' : ℤ)) →
      qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 =
        qSideMap left X true (Zhat (shiftSeq ξ' (n' : ℤ))) 0 →
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n' ∪ hatEdgeId ξ' n' ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n' : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n' (q' 0)) := by
  intro ξ ξ' hξ hξ' k k' n n' q q' hk hk' hkn hkn' hq hq' hhat hqs
  have W := h2walk_of_good hξ hk hkn hq
  have W' := h2walk_of_good hξ' hk' hkn' hq'
  -- the piece `C`
  obtain ⟨cC, hcC⟩ := ballOfSub_spec_of_root W.hGz.1 W.hGz.2 (PrimeEdges ξ n) (betaFlags ξ n)
    (betaE_prime W.hc 0) (edgeEnd_lamId (shiftSeq ξ 0) (n + jbeta ξ n 0) false)
  have hC : ∃ c, ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n) (betaFlags ξ n) (betaE ξ n 0) = some c ∧
      ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n') (betaFlags ξ' n') (betaE ξ' n' 0) = some c := by
    refine ⟨cC, hcC.1, ?_⟩
    rw [← hatMap'_eq_betaE W'.hc W'.hW1 W'.hUL W'.hGz, ← hhat,
      hatMap'_eq_betaE W.hc W.hW1 W.hUL W.hGz]
    exact hcC.1
  -- the piece `A`
  obtain ⟨cA, hcA⟩ := ballOfSub_spec_of_root W.hGz.1 W.hGz.2 (leftA ξ n q) ∅ W.root_mem W.root_edge
  have hA : ∃ c, ballOfSub (shiftSeq ξ 0) (leftA ξ n q) ∅ (hatEdgeId ξ n (q 0)) = some c ∧
      ballOfSub (shiftSeq ξ' 0) (leftA ξ' n' q') ∅ (hatEdgeId ξ' n' (q' 0)) = some c := by
    refine ⟨cA, hcA.1, ?_⟩
    rw [← W'.hball, ← hqs, W.hball]
    exact hcA.1
  -- the glued restriction
  obtain ⟨x, hx⟩ := ballOfSub_spec_of_root W.hGz.1 W.hGz.2 (PrimeEdges ξ n ∪ leftA ξ n q) ∅
    (Or.inr W.root_mem) W.root_edge
  obtain ⟨x', hx'⟩ := ballOfSub_spec_of_root W'.hGz.1 W'.hGz.2 (PrimeEdges ξ' n' ∪ leftA ξ' n' q') ∅
    (Or.inr W'.root_mem) W'.root_edge
  refine localMap_ext_of_ballEq (by rw [hx.1]; rfl) (by rw [hx'.1]; rfl) fun R => ?_
  obtain ⟨K0, K0', hK⟩ := h2_pair_iso W W' hC hA R
  exact ballEq_of_eventually_restrPartIso ⟨K0, K0', hK⟩

/-- **Non-vacuity of `H2Walk`:** almost surely, at every west time there is a most-left geodesic and the data
`H2Walk` holds. -/
theorem h2walk_nonvacuous (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, k ≤ 0 → ∃ (n : ℕ) (q : ℕ → ℕ), tauK (shiftSeq ξ 0) k = some n ∧
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧ H2Walk left X ξ n q := by
  filter_upwards [h2good_ae W X left, ae_tauK_isSome W] with ξ hξ ht k hk
  obtain ⟨n, hn⟩ := ht k
  obtain ⟨q, -, hq, -⟩ := hξ.1.2.2.2.1 k n hn
  exact ⟨n, q, hn, hq, h2walk_of_good hξ hk hn hq⟩

/-- **Lemma 4.5 from the pointwise gluing statement `h1` of clause 1 alone** (conditional helper: `h2` is
discharged by `h2_of_good`). -/
theorem lemma45_of_glue_h1 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) (G : (ℤ → Step) → Prop)
    (hG : ∀ᵐ ξ ∂W.lawZ, G ξ)
    (h1 : ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (n : ℕ) (q q' : ℕ → ℕ),
      0 ≤ k → 0 ≤ k' → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n →
      (List.range n).map (shiftSeq ξ 0) = (List.range n).map (shiftSeq ξ' 0) →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n : ℤ))) 0 q' →
      qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 = qSideMap left X true (Zhat (shiftSeq ξ' (n : ℤ))) 0 →
      hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n : ℤ)) →
      ballOfSub (shiftSeq ξ 0) (OldEdges ξ n ∪ PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (shiftSeq ξ' 0) (OldEdges ξ' n ∪ PrimeEdges ξ' n ∪ hatEdgeId ξ' n ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n (q' 0))) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left X true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left X false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left X true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left X false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left X true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_glue_loc W X left k (fun ξ => G ξ ∧ H2Good left X ξ)
    (by filter_upwards [hG, h2good_ae W X left] with ξ a b using ⟨a, b⟩)
    (fun ξ ξ' hξ hξ' => h1 ξ ξ' hξ.1 hξ'.1)
    (fun ξ ξ' hξ hξ' k k' n n' q q' hk hk' hkn hkn' hq hq' hh hqs =>
      h2_of_good left X ξ ξ' hξ.2 hξ'.2 k k' n n' q q' hk hk' hkn hkn' hq hq' hh hqs)

end BipolarBusemann.Internal.Section4

end
