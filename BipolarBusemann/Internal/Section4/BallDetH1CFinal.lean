module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1CMain

/-!
# `h1`: clause 1 (left side, `k ≥ 0`) of Lemma 4.5, pointwise: the determination (packet H1B-F)

* `h1walk_nonvacuous`: almost surely, at every east time `η_k`, `k ≥ 1`, there is a most-left geodesic and the data
  `H1Walk` holds.
* `h1_of_good`: **the hypothesis `h1` of `lemma45_of_glue_h1` / `hdet_of_glue_loc`**, for the almost sure event
  `H1Good left X`: for walks of the event with the same past up to `n = τ_k`, `k ≥ 0`, the same `hatMap'` and the same
  `qSideMap` of `M(ẑ)`, the restrictions of `M_{0,∞}` to `OldEdges ∪ PrimeEdges ∪ ι '' closed left side of q` have
  equal limits.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- **Non-vacuity of `H1Walk`:** almost surely, at every east time `η_k`, `k ≥ 1`, there is a most-left geodesic and
the data `H1Walk` holds. -/
theorem h1walk_nonvacuous (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, 0 < k → ∃ (m : ℕ) (q : ℕ → ℕ), eta (shiftSeq ξ 0) k = m + 1 ∧
      IsQMostGeodesic left X (Zhat (shiftSeq ξ ((m + 1 : ℕ) : ℤ))) 0 q ∧ H1Walk left X ξ m q := by
  filter_upwards [h1good_ae W X left] with ξ hξ k hk
  have hR := hR_of_oscZ hξ.1.1.1
  obtain ⟨m, hm, -, -⟩ := east_time_struct hR hk
  have htau : tauK (shiftSeq ξ 0) ((k : ℕ) : ℤ) = some (m + 1) := by rw [tauK_pos hR k, hm]
  obtain ⟨q, -, hq, -⟩ := hξ.1.1.2.2.2.1 _ _ htau
  exact ⟨m, q, hm, hq, h1walk_of_good hξ hk hm hq⟩

/-- **Clause 1 (left side, `k ≥ 0`) of Lemma 4.5, pointwise: the hypothesis `h1` of `lemma45_of_glue_h1`**, for the
almost sure event `H1Good left X`. -/
theorem h1_of_good (left : Bool) (X : XDPKind) :
    ∀ ξ ξ' : ℤ → Step, H1Good left X ξ → H1Good left X ξ' → ∀ (k k' : ℤ) (n : ℕ) (q q' : ℕ → ℕ),
      0 ≤ k → 0 ≤ k' → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n →
      (List.range n).map (shiftSeq ξ 0) = (List.range n).map (shiftSeq ξ' 0) →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n : ℤ))) 0 q' →
      qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 = qSideMap left X true (Zhat (shiftSeq ξ' (n : ℤ))) 0 →
      hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n : ℤ)) →
      ballOfSub (shiftSeq ξ 0) (OldEdges ξ n ∪ PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (shiftSeq ξ' 0) (OldEdges ξ' n ∪ PrimeEdges ξ' n ∪ hatEdgeId ξ' n ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n (q' 0)) := by
  intro ξ ξ' hξ hξ' k k' n q q' hk hk' hkn hkn' hpast hq hq' hqs hhat
  have hR := hR_of_oscZ hξ.1.1.1
  have hR' := hR_of_oscZ hξ'.1.1.1
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, by omega⟩
  obtain ⟨kn', rfl⟩ : ∃ kn' : ℕ, k' = kn' := ⟨k'.toNat, by omega⟩
  have hn : n = eta (shiftSeq ξ 0) kn := Option.some.inj (hkn.symm.trans (tauK_pos hR kn))
  have hn' : n = eta (shiftSeq ξ' 0) kn' := Option.some.inj (hkn'.symm.trans (tauK_pos hR' kn'))
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · -- `n = 0`: clause 1 is clause 2
    have hO : ∀ ζ : ℤ → Step, OldEdges ζ 0 = ∅ := by
      intro ζ
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, ⟨t, ht, -⟩, -⟩
      omega
    rw [hO ξ, hO ξ', Set.empty_union, Set.empty_union]
    exact h2_of_good left X ξ ξ' hξ.1 hξ'.1 0 0 0 0 q q' le_rfl le_rfl (tauK_zero hR) (tauK_zero hR')
      hq hq' hhat hqs
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hkpos : 0 < kn := by
      rcases Nat.eq_zero_or_pos kn with h | h
      · rw [h, eta_zero] at hn; omega
      · exact h
    have hkpos' : 0 < kn' := by
      rcases Nat.eq_zero_or_pos kn' with h | h
      · rw [h, eta_zero] at hn'; omega
      · exact h
    have Wk := h1walk_of_good hξ hkpos hn.symm hq
    have Wk' := h1walk_of_good hξ' hkpos' hn'.symm hq'
    have hT' : stageN (shiftSeq ξ' 0) m = stageN (shiftSeq ξ 0) m :=
      Meas.stageN_congr fun i hi => (List.map_inj_left.1 hpast i (List.mem_range.2 (by omega))).symm
    -- step 1: the piece inside `M_{n,∞}` (clause 2 for the shifted walks)
    have hH := hξ.2.1 ((m + 1 : ℕ) : ℤ)
    have hH' := hξ'.2.1 ((m + 1 : ℕ) : ℤ)
    have h1 := h2_of_good left X (shZ ((m + 1 : ℕ) : ℤ) ξ) (shZ ((m + 1 : ℕ) : ℤ) ξ') hH hH' 0 0 0 0 q q'
      le_rfl le_rfl (tauK_zero (hR_of_oscZ hH.1.1)) (tauK_zero (hR_of_oscZ hH'.1.1))
      (by rw [shiftSeq_shZ_cast_zero]; exact hq) (by rw [shiftSeq_shZ_cast_zero]; exact hq')
      (by rw [shiftSeq_shZ_cast_zero, shiftSeq_shZ_cast_zero]; exact hhat)
      (by rw [shiftSeq_shZ_cast_zero, shiftSeq_shZ_cast_zero]; exact hqs)
    rw [shiftSeq_shZ_cast_zero, shiftSeq_shZ_cast_zero] at h1
    -- step 2: the piece as a flagged restriction of `M_{0,∞}`
    have hC := Wk.hpiece.symm.trans (h1.trans Wk'.hpiece)
    -- step 3: the old map glued along `T⁻.UL`
    have hs := Wk.hset
    have hs' := Wk'.hset
    have hSh' := Wk'.hSh
    have hpred' := Wk'.hpred
    have hXold' := Wk'.hXold
    rw [hT'] at hs' hSh' hpred' hXold'
    rw [hs, hs']
    obtain ⟨x, hx⟩ := ballOfSub_spec_of_root Wk.hGz.1 Wk.hGz.2
      ({e | e < (stageN (shiftSeq ξ 0) m).E.length} ∪ (PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q)) ∅
      (Or.inr Wk.hrootD) Wk.hrootE
    obtain ⟨x', hx'⟩ := ballOfSub_spec_of_root Wk'.hGz.1 Wk'.hGz.2
      ({e | e < (stageN (shiftSeq ξ 0) m).E.length} ∪ (PrimeEdges ξ' (m + 1) ∪ leftA ξ' (m + 1) q')) ∅
      (Or.inr Wk'.hrootD) Wk'.hrootE
    refine localMap_ext_of_ballEq (by rw [hx.1]; rfl) (by rw [hx'.1]; rfl) fun r => ?_
    exact ballEq_glueC (R := r + (stageN (shiftSeq ξ 0) m).UL.length + 1) (stageN (shiftSeq ξ 0) m)
      Wk.hGz.1 Wk.hGz.2 Wk'.hGz.1 Wk'.hGz.2 Wk.hrootD Wk'.hrootD Wk.hrootE Wk'.hrootE rfl hT' Wk.hUR
      Wk.hSh hSh' Wk.hpred hpred' Wk.hXold hXold' le_rfl (BallEq.of_eq hC)

end BipolarBusemann.Internal.Section4

end
