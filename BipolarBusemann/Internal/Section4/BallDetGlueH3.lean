module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueShared
public import BipolarBusemann.Internal.Section4.BallDetReduce
public import BipolarBusemann.Internal.Section4.Prop41LawFreezeAE

/-!
# `BallDet`, clause 3: the gluing determination for two walks (packet BALLDET-F)

Setting of `CompareBase` for two walks `ξ`, `ξ'` with the same old stage `T = stageN ζ₀ n = stageN ζ₀' n` at a west
time `n` (`T.UL = [T.active]`): `D = ι '' (closed right side of q in M(ẑ))`.

* `restrPartIso_of_ksub_ballCls`: two restrictions with the same radius-`R` class are related by a `RestrPartIso`.
* `glue3_late`: the per-walk facts in late stages: the class of the piece, `GlueNext`, the first return from the
  root (`star_next`), the chain of stubs (`stage_chain_next`), the flags (`flags_late`) and the presence of the
  piece (`present_late`), and the shared edges (`shared_iff`).
* `ballEq_glue3`: **clause 3 for a pair of walks.**  If the radius-`R` classes of the two pieces agree,
  `R ≥ r + |T.UR| + 2`, the radius-`r` classes of the restrictions to `Old ∪ D` agree.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem restrPartIso_of_ksub_ballCls {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' N N' : ℕ} {A : RFMap N}
    {A' : RFMap N'} (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A') {R : ℕ}
    (h : ballCls A' R = ballCls A R) : ∃ f : ℕ → ℕ, RestrPartIso R s s' D X D' X' ρ ρ' f := by
  classical
  obtain ⟨ι, hι⟩ := exists_partIso_of_ballCls_eq (A := A) (B := A') (r := R) h
  let f : ℕ → ℕ := fun d =>
    if hd : ∃ x, (K.e x).1 = d then (K'.e (ι hd.choose)).1 else 0
  have hf : ∀ x, f (K.e x).1 = (K'.e (ι x)).1 := by
    intro x
    have hd : ∃ y, (K.e y).1 = (K.e x).1 := ⟨x, rfl⟩
    have : hd.choose = x := K.e.injective (Subtype.ext hd.choose_spec)
    simp only [f, dite_eq_left hd, this]
  exact ⟨f, N, N', A, A', K, K', ι, hι, fun x _ => (hf x).symm⟩

variable {ξ : ℤ → Step} {n : ℕ}

/-- **The per-walk facts in late stages.** -/
theorem glue3_late (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind}
    {q : ℕ → ℕ} (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)
    (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c) (hR0 : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
      {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
    (T : KState) (hTe : stageN (shiftSeq ξ 0) n = T) (R : ℕ) :
    ∃ y : LocalMap,
      ballOfSub (shiftSeq ξ 0)
        (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
        (hatEdgeId ξ n (q 0)) = some y ∧
      (∀ e, e < T.E.length →
        (e ∈ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false ↔
          e ∈ T.active :: T.UR)) ∧
      ∃ j0, ∀ j, j0 ≤ j →
        GlueNext T (stageN (shiftSeq ξ 0) (n + j))
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∧
        (∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN (shiftSeq ξ 0) (n + j))
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
          (2 * hatEdgeId ξ n (q 0)) A) ∧ ballCls A R = y.1 R) ∧
        StageNext (stageN (shiftSeq ξ 0) (n + j))
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
          (2 * hatEdgeId ξ n (q 0)) (2 * T.active) ∧
        (∀ i (hi : i < T.UR.length), StageNext (stageN (shiftSeq ξ 0) (n + j))
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
          (2 * (T.active :: T.UR)[i]'(by simp; omega) + 1) (2 * T.UR[i])) ∧
        (∀ e, e < T.E.length → (((stageN (shiftSeq ξ 0) (n + j)).E[e]?.map ERec.missing) = some true ↔
          ((T.edge e).missing = true ∧ e ∉ T.UR))) ∧
        (∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j))
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
          (2 * hatEdgeId ξ n (q 0)) R d →
          ((stageN (shiftSeq ξ 0) (n + j)).E[d / 2]?.map ERec.missing) ≠ some true) := by
  subst hTe
  set D := hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false with hDdef
  have hr := range_hat_comp ξ n q
  have hP0D : hatEdgeId ξ n (q 0) ∈ D :=
    ⟨q 0, mem_sideEdgesHalf_false.2 (Or.inl ⟨0, rfl⟩), rfl⟩
  have hDact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ 0) e := by
    rintro e ⟨eh, heh, rfl⟩
    obtain ⟨i, rfl⟩ := sideEdges_active hg hq false eh heh
    rw [hatEdgeId_lam]
    exact ⟨_, rfl⟩
  have hSh := fun e (he : e < (stageN (shiftSeq ξ 0) n).E.length) => shared_iff hc hg hq hR0 he
  obtain ⟨y, hy, hspec⟩ := ballOfSub_spec_of_root hL hR0 D ∅ hP0D hP.1
  obtain ⟨kR, hkR, hcls⟩ := hspec R
  obtain ⟨kfz, hfz⟩ := p41_exists_fz (shiftSeq ξ 0) hL hR0 (endId_lt_nv (shiftSeq ξ 0) n)
  obtain ⟨kp, hpres⟩ := present_late hL hR0 D hDact hP.1 R
  refine ⟨y, hy, hSh, max (max kR kfz) (max kp (eta (shiftSeq ξ 0) n)), fun j hj => ?_⟩
  have h1 : kR ≤ n + j := by have := le_max_left kR kfz; have := le_max_left (max kR kfz) (max kp (eta (shiftSeq ξ 0) n)); omega
  have h2 : kfz ≤ n + j := by have := le_max_right kR kfz; have := le_max_left (max kR kfz) (max kp (eta (shiftSeq ξ 0) n)); omega
  have h3 : kp ≤ n + j := by have := le_max_left kp (eta (shiftSeq ξ 0) n); have := le_max_right (max kR kfz) (max kp (eta (shiftSeq ξ 0) n)); omega
  have h4 : eta (shiftSeq ξ 0) n ≤ n + j := by have := le_max_right kp (eta (shiftSeq ξ 0) n); have := le_max_right (max kR kfz) (max kp (eta (shiftSeq ξ 0) n)); omega
  have hP0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length :=
    lt_of_lt_of_le hkR (stageN_E_mono _ h1)
  refine ⟨glueNext_stage _ n j D, ?_, ?_, fun i hi => stage_chain_next _ n j hSh hi,
    fun e he => flags_late hR0 n h4 he, fun d hd => hpres _ h3 d hd⟩
  · obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ 0) (n + j)) D ∅
      (r0 := 2 * hatEdgeId ξ n (q 0)) ⟨by omega, by rw [show 2 * hatEdgeId ξ n (q 0) / 2 = hatEdgeId ξ n (q 0) by omega]; exact hP0D⟩
    exact ⟨N, A, ⟨K⟩, hcls _ h1 N A K⟩
  · refine star_next (P := fun i => hatEdgeId ξ n (q i)) hP (by rw [hr]; exact hJ)
      (endId_false_eq' _ n).symm ?_ ?_ hDact hSh hfz h2 hP0S
    · rw [hr, hside]; exact Set.subset_union_right
    · intro e he hne
      rw [hr, hside] at he
      rcases he with h | h
      · have : e < (stageN (shiftSeq ξ 0) n).E.length := h
        omega
      · exact h

/-- **Clause 3 for a pair of walks.** -/
theorem ballEq_glue3 {ξ' : ℤ → Step} {X : XDPKind} {q q' : ℕ → ℕ} {r R : ℕ}
    (hc : CmpCtx ξ n) (hc' : CmpCtx ξ' n)
    (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (hg' : BeadGood (Zhat (shiftSeq ξ' (n : ℤ))))
    (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)
    (hq' : IsInfGeodesic X (Zhat (shiftSeq ξ' (n : ℤ))) 0 q')
    (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c) (hR0 : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c)
    (hL' : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ' 0) m ≤ c) (hR0' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ' 0) m ≤ c)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hP' : IsInfGeodesic X (shiftSeq ξ' 0) (endId (shiftSeq ξ' 0) n false)
      (fun i => hatEdgeId ξ' n (q' i)))
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hJ' : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ' 0) (hatEdgeId ξ' n '' Set.range q') →
      f ∈ LeftFacesHalf (shiftSeq ξ' 0) (hatEdgeId ξ' n '' Set.range q') → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
      {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false)
    (hside' : SideEdgesHalf (shiftSeq ξ' 0) (hatEdgeId ξ' n '' Set.range q') false =
      {e | e < (stageN (shiftSeq ξ' 0) n).E.length} ∪
        hatEdgeId ξ' n '' SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') false)
    (hT : stageN (shiftSeq ξ' 0) n = stageN (shiftSeq ξ 0) n)
    (hW : (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active])
    (hRr : r + (stageN (shiftSeq ξ 0) n).UR.length + 2 ≤ R)
    (hEq : BallEq R
      (ballOfSub (shiftSeq ξ 0)
        (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
        (hatEdgeId ξ n (q 0)))
      (ballOfSub (shiftSeq ξ' 0)
        (hatEdgeId ξ' n '' SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') false) ∅
        (hatEdgeId ξ' n (q' 0)))) :
    BallEq r
      (ballOfSub (shiftSeq ξ 0) ({e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false) ∅
        (hatEdgeId ξ n (q 0)))
      (ballOfSub (shiftSeq ξ' 0) ({e | e < (stageN (shiftSeq ξ' 0) n).E.length} ∪
        hatEdgeId ξ' n '' SideEdgesHalf (Zhat (shiftSeq ξ' (n : ℤ))) (Set.range q') false) ∅
        (hatEdgeId ξ' n (q' 0))) := by
  obtain ⟨y, hy, hSh, j0, hlate⟩ := glue3_late hc hg hq hL hR0 hP hJ hside _ rfl R
  obtain ⟨y', hy', hSh', j0', hlate'⟩ := glue3_late hc' hg' hq' hL' hR0' hP' hJ' hside' _ hT R
  have hyy : y.1 R = y'.1 R := hEq y y' hy hy'
  rw [hT]
  refine ballEq_of_eventually_restrPartIso ⟨n + j0, n + j0', fun k hk k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', k' = n + j' := ⟨k' - n, by omega⟩
  obtain ⟨G, ⟨N, A, ⟨K⟩, hA⟩, h0, hch, hfl, hpr⟩ := hlate j (by omega)
  obtain ⟨G', ⟨N', A', ⟨K'⟩, hA'⟩, h0', hch', hfl', -⟩ := hlate' j' (by omega)
  obtain ⟨f₂, hf₂⟩ := restrPartIso_of_ksub_ballCls K K' (R := R) (by rw [hA, hA', hyy])
  have hT0 := good_stageN (shiftSeq ξ 0) n
  refine ⟨_, restrPartIso_glue_chain G G' ((stageN (shiftSeq ξ 0) n).active :: (stageN (shiftSeq ξ 0) n).UR)
    (by simp) (by simp; omega) hf₂ hSh hSh' h0 h0' (fun i hi => hch i (by simpa using hi))
    (fun i hi => hch' i (by simpa using hi)) (west_anchor hT0 hW)
    (fun e he => (hfl' e he).trans (hfl e he).symm) (fun d hd _ => hpr d hd)⟩

end BipolarBusemann.Internal.Section4

end
