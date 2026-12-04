module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueH3Ae
public import BipolarBusemann.Internal.Section4.Lemma45DoneMeas

/-!
# Lemma 4.5 from pointwise gluing statements for clauses 1 and 2 (packet BALLDET-F, round 3)

`BallDet` asks for a radius `R` depending only on the target radius `r` (and the past list).  For clause 3 this
holds (`glue3_det`: the interface of the old map and the piece is finite, `R = r + |UR| + 2`).  For clauses 1 and 2
the two pieces `M̂'` and the left part of `M̂` are glued along the *infinite* path `β_n`, and a single large face of
`M̂'` can bring a far vertex of `β_n` within bounded distance of the root, so no radius depending on `r` alone can
work.  What `lemma45_of_determined` needs is only the pointwise determination `hdet`.

* `hdet_of_glue_loc`: **conditional helper.**  The hypothesis `hdet` of `lemma45_of_determined` from the two
  *pointwise* gluing statements `h1`, `h2` (equal pieces give equal glued restrictions `ballOfSub ζ₀ D ∅ (ι (q 0))`,
  `D` the glued edge set of clauses 1, 2) for an almost sure event `G`; clause 3 is `glue3_det`.
* `lemma45_of_glue_loc`: **conditional helper** (not the statement `lemma45`): the conclusion of Lemma 4.5 from
  `h1`, `h2`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

theorem hdet_of_glue_loc (W : Weights) (X : XDPKind) (left : Bool) (G : (ℤ → Step) → Prop)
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
          SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n (q' 0)))
    (h2 : ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (n n' : ℕ) (q q' : ℕ → ℕ),
      k ≤ 0 → k' ≤ 0 → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n' →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n' : ℤ))) 0 q' →
      hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n' : ℤ)) →
      qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 =
        qSideMap left X true (Zhat (shiftSeq ξ' (n' : ℤ))) 0 →
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n' ∪ hatEdgeId ξ' n' ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n' : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n' (q' 0))) :
    ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
        (0 ≤ k → 0 ≤ k' → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X false (shiftSeq ξ 0) k = qSideMap left X false (shiftSeq ξ' 0) k') := by
  let P : (ℤ → Step) → Prop := fun ξ => G ξ ∧ Glue3Good left X ξ ∧
    (∀ k : ℤ, ∃ n : ℕ, tauK (shiftSeq ξ 0) k = some n) ∧
    (∀ (k : ℤ) (side : Bool), (qSideMap left X side (shiftSeq ξ 0) k).isSome) ∧
    (∀ (k : ℤ) (n : ℕ), 0 ≤ k → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          OldEdges ξ n ∪ PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∧
    (∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
  have hP : ∀ᵐ ξ ∂W.lawZ, P ξ := by
    filter_upwards [hG, glue3_ae W X left, ae_tauK_isSome W, ae_qSide_isSome W X left,
      ae_sideEdges_left_old_prime_hat W X left, ae_sideEdges_left_prime_hat W X left]
      with ξ a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have side : ∀ ξ, P ξ → ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∃ q : ℕ → ℕ,
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧ ∀ side : Bool,
        qSideMap left X side (shiftSeq ξ 0) k =
          ballOfSub (shiftSeq ξ 0) (SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) side) ∅
            (hatEdgeId ξ n (q 0)) := by
    intro ξ hξ k n hn
    obtain ⟨q, -, hq, hqk⟩ := hξ.2.1.2.2.2.1 k n hn
    refine ⟨q, hq, fun side => ?_⟩
    unfold qSideMap
    rw [hqk]
    simp only [Option.bind_some]
    rw [range_hat_comp]
  refine ⟨{ξ | P ξ}, by simpa [Set.compl_ofPred] using ae_iff.1 hP, fun ξ hξ ξ' hξ' k k' => ⟨?_, ?_, ?_⟩⟩
  · intro hk hk' hp hA hC
    obtain ⟨n, hn⟩ := hξ.2.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.2.1 k'
    obtain ⟨e1, e2, e3⟩ := pastOf_eq_length hn rfl
    obtain ⟨e1', e2', e3'⟩ := pastOf_eq_length hn' hp.symm
    have hnn : n = n' := by rw [e1, e1']
    subst hnn
    rw [e3] at hA hC
    rw [e3'] at hA hC
    rw [← e1] at hA hC e2 e2'
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    rw [hs true, hs' true, hξ.2.2.2.2.1 k _ hk hn q hq, hξ'.2.2.2.2.1 k' _ hk' hn' q' hq']
    exact h1 ξ ξ' hξ.1 hξ'.1 k k' n q q' hk hk' hn hn' (e2.trans e2'.symm) hq hq' hA hC
  · intro hk hk' hC hA
    obtain ⟨n, hn⟩ := hξ.2.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.2.1 k'
    have e3 : tauZ ξ k = (n : ℤ) := by simp [tauZ, hn]
    have e3' : tauZ ξ' k' = (n' : ℤ) := by simp [tauZ, hn']
    rw [e3, e3'] at hA hC
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    rw [hs true, hs' true, hξ.2.2.2.2.2 k _ hk hn q hq, hξ'.2.2.2.2.2 k' _ hk' hn' q' hq']
    exact h2 ξ ξ' hξ.1 hξ'.1 k k' n n' q q' hk hk' hn hn' hq hq' hC hA
  · intro hk hk' hp hA
    refine localMap_ext_of_ballEq (hξ.2.2.2.1 k false) (hξ'.2.2.2.1 k' false) fun r => ?_
    obtain ⟨n, hn⟩ := hξ.2.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.2.1 k'
    obtain ⟨e1, e2, e3⟩ := pastOf_eq_length hn rfl
    obtain ⟨e1', e2', e3'⟩ := pastOf_eq_length hn' hp.symm
    rw [e3] at hA
    rw [e3'] at hA
    rw [e1] at hn
    rw [e1'] at hn'
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    obtain ⟨R, hR⟩ := glue3_det X left r (pastOf ξ k)
    rw [hs false, hs' false, hξ.2.1.2.2.2.2.2.2.2 k _ hk hn q hq,
      hξ'.2.1.2.2.2.2.2.2.2 k' _ hk' hn' q' hq']
    exact hR ξ ξ' hξ.2.1 hξ'.2.1 k k' q q' hk hk' hn hn' e2 e2' hq hq' (BallEq.of_eq hA)

/-- **Lemma 4.5 from the pointwise gluing statements of clauses 1 and 2** (conditional helper). -/
theorem lemma45_of_glue_loc (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) (G : (ℤ → Step) → Prop)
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
          SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n (q' 0)))
    (h2 : ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (n n' : ℕ) (q q' : ℕ → ℕ),
      k ≤ 0 → k' ≤ 0 → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n' →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n' : ℤ))) 0 q' →
      hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n' : ℤ)) →
      qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 =
        qSideMap left X true (Zhat (shiftSeq ξ' (n' : ℤ))) 0 →
      ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n' ∪ hatEdgeId ξ' n' ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n' : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n' (q' 0))) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left X true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left X false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left X true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left X false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left X true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left X true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_determined W X left k (fun side k => aemeasurable_qSide_lawZ W X left k side)
    (hdet_of_glue_loc W X left G hG h1 h2)

end BipolarBusemann.Internal.Section4

end
