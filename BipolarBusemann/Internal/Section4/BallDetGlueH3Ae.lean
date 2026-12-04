module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueH3
public import BipolarBusemann.Internal.Section4.Lemma43WestMain
public import BipolarBusemann.Internal.Section4.Thm17iLengths
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# `BallDet`, clause 3: the gluing determination statement `h3` (packet BALLDET-F)

* `Glue3Good left X ξ`: the almost sure regularity used for clause 3; `glue3_ae`: it holds almost surely.
* `glue3_det`: **the hypothesis `h3` of `ballDet_of_glue`**, with `G = Glue3Good left X` and
  `R = r + |UR(M_{0,|l|})| + 2`: for `k, k' ≤ 0` with the same past `l`, the radius-`R` ball of the right side of
  `P̂` in `M(Ẑ)` determines the radius-`r` ball of `Old ∪ ι '' (right side of P̂)` in `M_{0,∞}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- the almost sure regularity used for clause 3 -/
def Glue3Good (left : Bool) (X : XDPKind) (ξ : ℤ → Step) : Prop :=
  OscZ ξ ∧
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → CmpCtx ξ n) ∧
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) ∧
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
    ∃ q : ℕ → ℕ, qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 = some q ∧
      IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧
      qGeod left X (shiftSeq ξ 0) k = some (fun i => hatEdgeId ξ n (q i))) ∧
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
    ∀ x : HalfPlane (Zhat (shiftSeq ξ (n : ℤ))),
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) x p) ∧
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
    ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q → ∀ side : Bool,
      ballOfSub (shiftSeq ξ 0)
        (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side)
        ∅ (hatEdgeId ξ n (q 0)) =
      ballOfSub (Zhat (shiftSeq ξ (n : ℤ))) (SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side)
        ∅ (q 0)) ∧
  (∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X (shiftSeq ξ 0) k = some p →
    RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range p) = ∅) ∧
  (∀ (k : ℤ) (n : ℕ), k ≤ 0 → tauK (shiftSeq ξ 0) k = some n →
    ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
        {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)

theorem glue3_ae (W : Weights) (X : XDPKind) (left : Bool) : ∀ᵐ ξ ∂W.lawZ, Glue3Good left X ξ := by
  filter_upwards [ae_oscZ W, cmpCtx_ae W, ae_beadGood_hat_tau W, ae_qGeod_hat W X left,
    ae_qmost_hat_tau W X left, ae_ball_hat W X left, ae_rightFaces_inter_leftFaces_empty W X left,
    ae_sideEdges_right_old_hat W X left] with ξ a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- the per-walk data of clause 3 at a west time -/
theorem glue3_data {left : Bool} {X : XDPKind} {ξ : ℤ → Step} (hξ : Glue3Good left X ξ) {k : ℤ} {n : ℕ}
    (hk : k ≤ 0) (hkn : tauK (shiftSeq ξ 0) k = some n) {q : ℕ → ℕ}
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) :
    IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)) ∧
    (∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False) ∧
    (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active] ∧
    qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0 =
      ballOfSub (shiftSeq ξ 0)
        (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
        (hatEdgeId ξ n (q 0)) := by
  obtain ⟨hO, hcmp, hbg, hgeo, huniq, hball, hJ1, hside⟩ := hξ
  obtain ⟨q', hq'0, hq'Q, hqk⟩ := hgeo k n hkn
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q := by
    have h := huniq k n hkn (endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false)
    rwa [endId_zero_false] at h
  have hqq : q = q' := hex0.unique hq hq'Q
  subst hqq
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hqk
    obtain ⟨v, hv, hnv, -⟩ := tauK_spec hkn
    rw [hx] at hv
    rw [hnv, ← Option.some.inj hv]
    exact hpq.1
  · have hJ := hJ1 _ _ hqk
    rw [range_hat_comp] at hJ
    intro f hfR hfL
    have : f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) ∩
        LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := ⟨hfR, hfL⟩
    rw [hJ] at this
    exact this
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨(-k).toNat, by omega⟩
    have hL := hL_of_oscZ hO
    have hn : n = Tk (shiftSeq ξ 0) j := Option.some.inj (hkn.symm.trans (tauK_neg hL j))
    rw [hn]
    exact west_UL hL j
  · unfold qSideMap
    rw [hq'0]
    simp only [Option.bind_some]
    exact (hball k n hkn q hq false).symm

/-- **The hypothesis `h3` of `ballDet_of_glue`.** -/
theorem glue3_det (X : XDPKind) (left : Bool) (r : ℕ) (l : List Step) :
    ∃ R : ℕ, ∀ ξ ξ' : ℤ → Step, Glue3Good left X ξ → Glue3Good left X ξ' →
      ∀ (k k' : ℤ) (q q' : ℕ → ℕ),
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
          (hatEdgeId ξ' l.length (q' 0))) := by
  refine ⟨r + (runSteps l).UR.length + 2, fun ξ ξ' hξ hξ' k k' q q' hk hk' hkn hkn' e2 e2' hq hq' hEq => ?_⟩
  obtain ⟨hP, hJ, hW, hs⟩ := glue3_data hξ hk hkn hq
  obtain ⟨hP', hJ', -, hs'⟩ := glue3_data hξ' hk' hkn' hq'
  rw [hs, hs'] at hEq
  have hT : stageN (shiftSeq ξ' 0) l.length = stageN (shiftSeq ξ 0) l.length :=
    Meas.stageN_congr fun i hi =>
      List.map_inj_left.1 (e2'.trans e2.symm) i (List.mem_range.2 hi)
  have hTl : stageN (shiftSeq ξ 0) l.length = runSteps l := by
    rw [stageN_eq_runSteps, e2]
  exact ballEq_glue3 (hξ.2.1 k _ hkn) (hξ'.2.1 k' _ hkn') (hξ.2.2.1 k _ hkn) (hξ'.2.2.1 k' _ hkn')
    hq.1 hq'.1 (hL_of_oscZ hξ.1) (hR_of_oscZ hξ.1) (hL_of_oscZ hξ'.1) (hR_of_oscZ hξ'.1) hP hP' hJ hJ'
    (hξ.2.2.2.2.2.2.2 k _ hk hkn q hq) (hξ'.2.2.2.2.2.2.2 k' _ hk' hkn' q' hq') hT hW
    (by rw [hTl]) hEq

end BipolarBusemann.Internal.Section4

end
