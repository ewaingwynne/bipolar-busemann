module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetOld
public import BipolarBusemann.Internal.Section4.RigidHdet
public import BipolarBusemann.Internal.Section4.Lemma45DoneMeas
public import BipolarBusemann.Internal.Transport.PartIsoBall

/-!
# `BallDet`, step 5 (top assembly): reduction to three deterministic gluing statements (packet BALLDET-F)

* `BallEq.mono`: equality of the radius-`R` balls of two local maps gives equality of the smaller balls.
* `ballDet_of_glue`: **conditional helper** (not `BallDet` itself).  `BallDet` from three *gluing determination*
  statements about explicit restrictions `ballOfSub ζ₀ D ∅ (ι (q 0))` of `M_{0,∞}`, where `D` is the glued edge set
  given by the set identifications (clauses 1, 2, 3: `ae_sideEdges_left_old_prime_hat`, `ae_sideEdges_left_prime_hat`,
  `ae_sideEdges_right_old_hat`).  The hypotheses are quantified over an arbitrary almost sure event `G`, so that the
  gluing statements may use any almost sure regularity.  All the measure theory, the `Option`/`bind` unpacking of
  `qSideMap`, and the identification `pastOf = l ⇒ τ_k = |l|` are done here.
  With `lemma45_of_ballDet_only` this gives Lemma 4.5 from the three gluing statements.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

/-- A larger ball of a local map determines the smaller ones. -/
theorem localMap_ball_mono {c c' : LocalMap} {r R : ℕ} (hrR : r ≤ R) (h : c.1 R = c'.1 R) :
    c.1 r = c'.1 r := by
  induction R, hrR using Nat.le_induction with
  | base => exact h
  | succ R _ ih =>
    apply ih
    obtain ⟨D, _, _, A, hA1, hA2⟩ := c.2 R
    obtain ⟨D', _, _, A', hA1', hA2'⟩ := c'.2 R
    obtain ⟨ι, hι⟩ := exists_partIso_of_ballCls_eq (A := A) (B := A') (r := R + 1)
      (by rw [hA2, hA2', h])
    rw [← hA1, ← hA1']
    exact ((hι.mono (Nat.le_succ R)).ballCls_eq).symm

theorem BallEq.mono {a b : Option LocalMap} {r R : ℕ} (hrR : r ≤ R) (h : BallEq R a b) : BallEq r a b :=
  fun c c' ha hb => localMap_ball_mono hrR (h c c' ha hb)

theorem pastOf_eq_length {ξ : ℤ → Step} {k : ℤ} {n : ℕ} {l : List Step}
    (hn : tauK (shiftSeq ξ 0) k = some n) (hl : pastOf ξ k = l) :
    n = l.length ∧ (List.range l.length).map (shiftSeq ξ 0) = l ∧ tauZ ξ k = (l.length : ℤ) := by
  have h1 : (List.range n).map (shiftSeq ξ 0) = l := by simpa [pastOf, hn] using hl
  have h2 : n = l.length := by rw [← h1]; simp
  refine ⟨h2, by rw [← h2]; exact h1, ?_⟩
  simp [tauZ, hn, h2]

theorem range_hat_comp (ξ : ℤ → Step) (n : ℕ) (q : ℕ → ℕ) :
    Set.range (fun i => hatEdgeId ξ n (q i)) = hatEdgeId ξ n '' Set.range q := by
  ext x; simp [Set.mem_range, Set.mem_image, eq_comm]

/-- **`BallDet` from the three gluing determination statements** (conditional helper). -/
theorem ballDet_of_glue (W : Weights) (X : XDPKind) (left : Bool) (G : (ℤ → Step) → Prop)
    (hG : ∀ᵐ ξ ∂W.lawZ, G ξ)
    (h1 : ∀ (r : ℕ) (l : List Step), ∃ R : ℕ, ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (q q' : ℕ → ℕ),
      0 ≤ k → 0 ≤ k' → tauK (shiftSeq ξ 0) k = some l.length → tauK (shiftSeq ξ' 0) k' = some l.length →
      (List.range l.length).map (shiftSeq ξ 0) = l → (List.range l.length).map (shiftSeq ξ' 0) = l →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (l.length : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (l.length : ℤ))) 0 q' →
      BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (l.length : ℤ))) 0)
        (qSideMap left X true (Zhat (shiftSeq ξ' (l.length : ℤ))) 0) →
      BallEq R (hatMap' (shiftSeq ξ (l.length : ℤ))) (hatMap' (shiftSeq ξ' (l.length : ℤ))) →
      BallEq r
        (ballOfSub (shiftSeq ξ 0) (OldEdges ξ l.length ∪ PrimeEdges ξ l.length ∪ hatEdgeId ξ l.length ''
          SideEdgesHalf (Zhat (shiftSeq ξ (l.length : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ l.length (q 0)))
        (ballOfSub (shiftSeq ξ' 0) (OldEdges ξ' l.length ∪ PrimeEdges ξ' l.length ∪ hatEdgeId ξ' l.length ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (l.length : ℤ))) (Set.range q') true) ∅
          (hatEdgeId ξ' l.length (q' 0))))
    (h2 : ∀ r : ℕ, ∃ R : ℕ, ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (n n' : ℕ) (q q' : ℕ → ℕ),
      k ≤ 0 → k' ≤ 0 → tauK (shiftSeq ξ 0) k = some n → tauK (shiftSeq ξ' 0) k' = some n' →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (n' : ℤ))) 0 q' →
      BallEq R (hatMap' (shiftSeq ξ (n : ℤ))) (hatMap' (shiftSeq ξ' (n' : ℤ))) →
      BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0)
        (qSideMap left X true (Zhat (shiftSeq ξ' (n' : ℤ))) 0) →
      BallEq r
        (ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n ∪ hatEdgeId ξ n ''
          SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∅ (hatEdgeId ξ n (q 0)))
        (ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n' ∪ hatEdgeId ξ' n' ''
          SideEdgesHalf (Zhat (shiftSeq ξ' (n' : ℤ))) (Set.range q') true) ∅ (hatEdgeId ξ' n' (q' 0))))
    (h3 : ∀ (r : ℕ) (l : List Step), ∃ R : ℕ, ∀ ξ ξ' : ℤ → Step, G ξ → G ξ' → ∀ (k k' : ℤ) (q q' : ℕ → ℕ),
      k ≤ 0 → k' ≤ 0 → tauK (shiftSeq ξ 0) k = some l.length → tauK (shiftSeq ξ' 0) k' = some l.length →
      (List.range l.length).map (shiftSeq ξ 0) = l → (List.range l.length).map (shiftSeq ξ' 0) = l →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (l.length : ℤ))) 0 q →
      IsQMostGeodesic left X (Zhat (shiftSeq ξ' (l.length : ℤ))) 0 q' →
      BallEq R (qSideMap left X false (Zhat (shiftSeq ξ (l.length : ℤ))) 0)
        (qSideMap left X false (Zhat (shiftSeq ξ' (l.length : ℤ))) 0) →
      BallEq r
        (ballOfSub (shiftSeq ξ 0) ({e | e < (stageN (shiftSeq ξ 0) l.length).E.length} ∪ hatEdgeId ξ l.length ''
          SideEdgesHalf (Zhat (shiftSeq ξ (l.length : ℤ))) (Set.range q) false) ∅ (hatEdgeId ξ l.length (q 0)))
        (ballOfSub (shiftSeq ξ' 0) ({e | e < (stageN (shiftSeq ξ' 0) l.length).E.length} ∪
          hatEdgeId ξ' l.length '' SideEdgesHalf (Zhat (shiftSeq ξ' (l.length : ℤ))) (Set.range q') false) ∅
          (hatEdgeId ξ' l.length (q' 0)))) :
    BallDet W X left := by
  -- the almost sure event
  let P : (ℤ → Step) → Prop := fun ξ => G ξ ∧ (∀ k : ℤ, ∃ n : ℕ, tauK (shiftSeq ξ 0) k = some n) ∧
    (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∃ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧
        qGeod left X (shiftSeq ξ 0) k = some (fun i => hatEdgeId ξ n (q i))) ∧
    (∀ (k : ℤ) (n : ℕ), 0 ≤ k → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          OldEdges ξ n ∪ PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∧
    (∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
          PrimeEdges ξ n ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true) ∧
    (∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
        SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
          {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
            hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
  have hP : ∀ᵐ ξ ∂W.lawZ, P ξ := by
    filter_upwards [hG, ae_tauK_isSome W, ae_qGeod_hat W X left, ae_sideEdges_left_old_prime_hat W X left,
      ae_sideEdges_left_prime_hat W X left, ae_sideEdges_right_old_hat W X left] with ξ a1 a2 a3 a4 a5 a6
    refine ⟨a1, a2, fun k n hn => ?_, a4, a5, a6⟩
    obtain ⟨q, -, hq, hqk⟩ := a3 k n hn
    exact ⟨q, hq, hqk⟩
  -- the shape of the glued side
  have side : ∀ ξ, P ξ → ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∃ q : ℕ → ℕ,
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧ ∀ side : Bool,
        qSideMap left X side (shiftSeq ξ 0) k =
          ballOfSub (shiftSeq ξ 0) (SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) side) ∅
            (hatEdgeId ξ n (q 0)) := by
    intro ξ hξ k n hn
    obtain ⟨q, hq, hqk⟩ := hξ.2.2.1 k n hn
    refine ⟨q, hq, fun side => ?_⟩
    unfold qSideMap
    rw [hqk]
    simp only [Option.bind_some]
    rw [range_hat_comp]
  refine ⟨{ξ | P ξ}, by simpa [Set.compl_ofPred] using ae_iff.1 hP, fun r l => ?_⟩
  obtain ⟨R1, hR1⟩ := h1 r l
  obtain ⟨R2, hR2⟩ := h2 r
  obtain ⟨R3, hR3⟩ := h3 r l
  refine ⟨max R1 (max R2 R3), fun ξ hξ ξ' hξ' k k' => ⟨?_, ?_, ?_⟩⟩
  · intro hk hk' hp hp' hA hC
    obtain ⟨n, hn⟩ := hξ.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.1 k'
    obtain ⟨e1, e2, e3⟩ := pastOf_eq_length hn hp
    obtain ⟨e1', e2', e3'⟩ := pastOf_eq_length hn' hp'
    subst e1
    rw [e3] at hA hC
    rw [e3'] at hA hC
    rw [e1'] at hn'
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    rw [hs true, hs' true, hξ.2.2.2.1 k _ hk hn q hq, hξ'.2.2.2.1 k' _ hk' hn' q' hq']
    exact hR1 ξ ξ' hξ.1 hξ'.1 k k' q q' hk hk' hn hn' e2 e2' hq hq'
      (hA.mono (le_max_left _ _)) (hC.mono (le_max_left _ _))
  · intro hk hk' hC hA
    obtain ⟨n, hn⟩ := hξ.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.1 k'
    have e3 : tauZ ξ k = (n : ℤ) := by simp [tauZ, hn]
    have e3' : tauZ ξ' k' = (n' : ℤ) := by simp [tauZ, hn']
    rw [e3, e3'] at hA hC
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    rw [hs true, hs' true, hξ.2.2.2.2.1 k _ hk hn q hq, hξ'.2.2.2.2.1 k' _ hk' hn' q' hq']
    exact hR2 ξ ξ' hξ.1 hξ'.1 k k' n n' q q' hk hk' hn hn' hq hq'
      (hC.mono ((le_max_left _ _).trans (le_max_right _ _)))
      (hA.mono ((le_max_left _ _).trans (le_max_right _ _)))
  · intro hk hk' hp hp' hA
    obtain ⟨n, hn⟩ := hξ.2.1 k
    obtain ⟨n', hn'⟩ := hξ'.2.1 k'
    obtain ⟨e1, e2, e3⟩ := pastOf_eq_length hn hp
    obtain ⟨e1', e2', e3'⟩ := pastOf_eq_length hn' hp'
    subst e1
    rw [e3] at hA
    rw [e3'] at hA
    rw [e1'] at hn'
    obtain ⟨q, hq, hs⟩ := side ξ hξ k _ hn
    obtain ⟨q', hq', hs'⟩ := side ξ' hξ' k' _ hn'
    rw [hs false, hs' false, hξ.2.2.2.2.2 k _ hk hn q hq, hξ'.2.2.2.2.2 k' _ hk' hn' q' hq']
    exact hR3 ξ ξ' hξ.1 hξ'.1 k k' q q' hk hk' hn hn' e2 e2' hq hq'
      (hA.mono ((le_max_right _ _).trans (le_max_right _ _)))

end BipolarBusemann.Internal.Section4

end
