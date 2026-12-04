module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2RHat
public import BipolarBusemann.Internal.Section4.BetaSimple
public import BipolarBusemann.Internal.Section4.BallDetH2RIdent
public import BipolarBusemann.Internal.Section4.BallDetH2Chain
public import BipolarBusemann.Internal.Section4.BallDetH2ChainA
public import BipolarBusemann.Internal.Section4.BallDetH2RRoot

/-!
# `h2`: the chain `β_n` inside the pieces (packet H2-rest, round 2, gap 3 for the real objects)

Setting of `CompareBase` at a west time `n`, `Z = shiftSeq ξ 0`, `ζ' = shiftSeq ξ n`.

* `jbeta ξ n k`: the index of the `k`-th edge of `β_n` among the edges `λ'_j` of `M_{n,∞}`; `betaE ξ n k` is
  `λ_{n + jbeta k}`, the `k`-th shared edge, read in `M_{0,∞}` (`betaE_prime`, `betaE_hat`, `shared_betaE`,
  `betaE_inj`).
* `endId_beta_iff`: the tails and heads of the edges `betaE k` coincide exactly when the vertices of the simple path
  `β_n` do (`bVtx_inj`).
* `chainC_step`: from the reverse dart of `betaE i` the first return to `PrimeEdges` is the forward dart of
  `betaE (i+1)`.
* `chainA_step`: from the forward dart of `betaE (i+1)` the first return to the closed left side `ι '' …` is the
  reverse dart of `betaE i`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation
variable {ξ : ℤ → Step} {n : ℕ}

open Classical in
/-- the index of the `k`-th edge of `β_n` among the edges `λ'_j` of `M_{n,∞}` -/
noncomputable def jbeta (ξ : ℤ → Step) (n k : ℕ) : ℕ :=
  if h : ∃ j, bedge (shiftSeq ξ (n : ℤ)) k = lamId (shiftSeq ξ (n : ℤ)) j then h.choose else 0

theorem jbeta_spec (hc : CmpCtx ξ n) (k : ℕ) :
    bedge (shiftSeq ξ (n : ℤ)) k = lamId (shiftSeq ξ (n : ℤ)) (jbeta ξ n k) ∧
    betaV ξ (n : ℤ) (Nat.succPNat k) = some ((n : ℤ) + (jbeta ξ n k : ℤ)) := by
  obtain ⟨t, ht, hnt, hb, -⟩ := beta_half_plane hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ k
  have hex : ∃ j, bedge (shiftSeq ξ (n : ℤ)) k = lamId (shiftSeq ξ (n : ℤ)) j := ⟨_, hb⟩
  have h1 : bedge (shiftSeq ξ (n : ℤ)) k = lamId (shiftSeq ξ (n : ℤ)) (jbeta ξ n k) := by
    unfold jbeta; rw [dif_pos hex]; exact hex.choose_spec
  refine ⟨h1, ?_⟩
  have h2 : jbeta ξ n k = (t - (n : ℤ)).toNat := KState.lamId_inj _ (h1.symm.trans hb)
  rw [ht, h2]
  congr 1
  omega

/-- vertex index of the tail / head of the `k`-th edge of `β_n` along `β_n` -/
def betaVi (k : ℕ) (σ : Bool) : ℕ := if σ then k + 1 else k

theorem bVtx_beta (hc : CmpCtx ξ n) (k : ℕ) (σ : Bool) :
    bVtx ξ (n : ℤ) (betaVi k σ) =
      some (Quot.mk (Glue ξ) ((n : ℤ) + (jbeta ξ n k : ℤ), σ)) := by
  have h := (jbeta_spec hc k).2
  cases σ
  · simpa [betaVi] using bVtx_tail ξ (n : ℤ) h
  · simpa [betaVi] using bVtx_of h

/-- **Vertices of `β_n` in `M_{0,∞}`:** the tail/head of the edges `e k = λ_{n + jbeta k}` coincide iff the
corresponding vertices of `β_n` do (`β_n` is a simple path). -/
theorem endId_beta_iff (hc : CmpCtx ξ n) (k m : ℕ) (σ σ' : Bool) :
    endId (shiftSeq ξ 0) (n + jbeta ξ n k) σ = endId (shiftSeq ξ 0) (n + jbeta ξ n m) σ' ↔
      betaVi k σ = betaVi m σ' := by
  constructor
  · intro h
    have g := (endId_eq_iff_glue ξ 0 (n + jbeta ξ n k) (n + jbeta ξ n m) σ σ').1 h
    have g' : Glue ξ ((n : ℤ) + (jbeta ξ n k : ℤ), σ) ((n : ℤ) + (jbeta ξ n m : ℤ), σ') := by
      simpa using g
    have hq : Quot.mk (Glue ξ) ((n : ℤ) + (jbeta ξ n k : ℤ), σ) =
        Quot.mk (Glue ξ) ((n : ℤ) + (jbeta ξ n m : ℤ), σ') := Quot.sound g'
    have := bVtx_beta hc k σ
    rw [hq, ← bVtx_beta hc m σ'] at this
    exact bVtx_inj hc.hA (bVtx_beta hc k σ) (by rw [hq]; exact bVtx_beta hc m σ')
  · intro h
    have hq : Quot.mk (Glue ξ) ((n : ℤ) + (jbeta ξ n k : ℤ), σ) =
        Quot.mk (Glue ξ) ((n : ℤ) + (jbeta ξ n m : ℤ), σ') := by
      have := bVtx_beta hc k σ
      rw [h] at this
      exact Option.some.inj (this.symm.trans (bVtx_beta hc m σ'))
    have g := (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hq
    refine (endId_eq_iff_glue ξ 0 (n + jbeta ξ n k) (n + jbeta ξ n m) σ σ').2 ?_
    simpa using g

/-- the `k`-th edge of `β_n` as an edge of `M_{0,∞}` -/
noncomputable def betaE (ξ : ℤ → Step) (n k : ℕ) : ℕ := lamId (shiftSeq ξ 0) (n + jbeta ξ n k)

theorem betaE_mem_beta (hc : CmpCtx ξ n) (k : ℕ) :
    lamId (shiftSeq ξ (n : ℤ)) (jbeta ξ n k) ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ)) := by
  have h1 : leftPathHalf (shiftSeq ξ (n : ℤ)) k (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) k) := leftPathHalf_bedge hc.hL hc.hR k
  exact ⟨k, by rw [h1, (jbeta_spec hc k).1]⟩

theorem betaE_prime (hc : CmpCtx ξ n) (k : ℕ) : betaE ξ n k ∈ PrimeEdges ξ n :=
  (side_iff_prime hc _).1 (Or.inl (betaE_mem_beta hc k))

theorem betaE_hat (hc : CmpCtx ξ n) (k : ℕ) :
    ∃ i, betaE ξ n k = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) := by
  obtain ⟨i', hji, -⟩ := beta_edge_hat hc (betaE_mem_beta hc k)
  exact ⟨i', by rw [hatEdgeId_lam, hji]; rfl⟩

/-- a shared edge is an edge `e k` of `β_n` -/
theorem shared_betaE (hc : CmpCtx ξ n) {i : ℕ}
    (h : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) ∈ PrimeEdges ξ n) :
    ∃ k, hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) = betaE ξ n k := by
  obtain ⟨m, hm⟩ := shared_mem_beta hc h
  rw [leftPathHalf_bedge hc.hL hc.hR] at hm
  have h2 := Option.some.inj hm
  rw [(jbeta_spec hc m).1] at h2
  have h3 := KState.lamId_inj _ h2
  exact ⟨m, by rw [hatEdgeId_lam, betaE, h3]⟩

theorem betaE_inj (hc : CmpCtx ξ n) {k m : ℕ} (h : betaE ξ n k = betaE ξ n m) : k = m := by
  have h1 := KState.lamId_inj _ h
  have h2 : jbeta ξ n k = jbeta ξ n m := by omega
  have := (endId_beta_iff hc k m true true).1 (by rw [h2])
  simpa [betaVi] using this

/-- the tail of the first edge of `β_n` is the root vertex of the west time -/
theorem betaE_zero_tail (hc : CmpCtx ξ n) :
    endId (shiftSeq ξ 0) (n + jbeta ξ n 0) false = endId (shiftSeq ξ 0) n false := by
  have t1 := (leftOutHalf_spec _ (bedge_leftOut hc.hL (ζ := shiftSeq ξ (n : ℤ)) 0)).2
  rw [(jbeta_spec hc 0).1, edgeEnd_lamId, bvtx_zero_eq hc.hL] at t1
  have := Option.some.inj t1
  exact (endId0_iff ξ n (jbeta ξ n 0) 0 false false).2 this

theorem vt_betaE_tail (hc : CmpCtx ξ n) {K : ℕ} {k : ℕ} (hk : betaE ξ n k < (stageN (shiftSeq ξ 0) K).E.length) :
    (stageN (shiftSeq ξ 0) K).vt (2 * betaE ξ n k) = endId (shiftSeq ξ 0) (n + jbeta ξ n k) false := by
  have h := edgeEnd_eq (shiftSeq ξ 0) hk false
  rw [betaE, edgeEnd_lamId] at h
  rw [vt_fwd]
  exact (Option.some.inj h).symm

theorem vt_betaE_head (hc : CmpCtx ξ n) {K : ℕ} {k : ℕ} (hk : betaE ξ n k < (stageN (shiftSeq ξ 0) K).E.length) :
    (stageN (shiftSeq ξ 0) K).vt (2 * betaE ξ n k + 1) = endId (shiftSeq ξ 0) (n + jbeta ξ n k) true := by
  have h := edgeEnd_eq (shiftSeq ξ 0) hk true
  rw [betaE, edgeEnd_lamId] at h
  rw [vt_bwd]
  have h' := (Option.some.inj h).symm
  simpa [betaE] using h'

theorem StageNext.vt_eq {S : KState} (hS : Good S) {D : Set ℕ} {d y : ℕ} (h : StageNext S D d y)
    (hd : d < 2 * S.E.length) : S.vt y = S.vt d := by
  obtain ⟨Y, hY, m, hm, hmY, -, -⟩ := (stageNext_iff_fret hS D ⟨d, hd⟩ y).1 h
  have := Good.vt_sameCycle hS (x := ⟨d, hd⟩) (y := Y) ⟨(m : ℤ), by rw [zpow_natCast]; exact hmY⟩
  rw [← hY]; exact this.symm

section Steps
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **The chain rule in `C`, identified with `β_n`.** -/
theorem chainC_step
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (i : ℕ) {k0 K : ℕ} (hK : k0 ≤ K) (hE0 : betaE ξ n i < (stageN (shiftSeq ξ 0) K).E.length)
    (hE1 : betaE ξ n (i + 1) < (stageN (shiftSeq ξ 0) K).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) (endId (shiftSeq ξ 0) (n + jbeta ξ n i) true)) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) K) (PrimeEdges ξ n) (2 * betaE ξ n i + 1) y) :
    y = 2 * betaE ξ n (i + 1) := by
  have hS := good_stageN (shiftSeq ξ 0) K
  have hsS : 2 * betaE ξ n i + 1 < 2 * (stageN (shiftSeq ξ 0) K).E.length := by omega
  have hfz' : p41Fz (stageN (shiftSeq ξ 0) k0) ((stageN (shiftSeq ξ 0) K).vt (2 * betaE ξ n i + 1)) := by
    rw [vt_betaE_head hc hE0]; exact hfz
  obtain ⟨hev, ⟨i', hi'⟩, hP'⟩ := chain_C hc hg hq hW hJ hside hK hsS hfz' (betaE_hat hc i) hy
  obtain ⟨ib, hib⟩ := betaE_hat hc (i + 1)
  have hyl : y < 2 * (stageN (shiftSeq ξ 0) K).E.length := by
    obtain ⟨_, _, _, h, _, _⟩ := hy; exact h
  have hvt := StageNext.vt_eq hS hy hsS
  rw [vt_betaE_head hc hE0] at hvt
  have hyE : y = 2 * (y / 2) := by omega
  have hlt : y / 2 < (stageN (shiftSeq ξ 0) K).E.length := by omega
  have hend1 : edgeEnd (shiftSeq ξ 0) (y / 2) false = some (endId (shiftSeq ξ 0) (n + jbeta ξ n i) true) := by
    rw [edgeEnd_tail_eq _ hlt, ← hvt, hyE, vt_fwd]; simp
  have hend2 : edgeEnd (shiftSeq ξ 0) (betaE ξ n (i + 1)) false =
      some (endId (shiftSeq ξ 0) (n + jbeta ξ n i) true) := by
    rw [betaE, edgeEnd_lamId]
    congr 1
    exact ((endId_beta_iff hc i (i + 1) true false).2 (by simp [betaVi])).symm
  have := beta_out_unique hc (i := i') (i' := ib) (by rw [← hi']; exact hP') (by rw [← hib]; exact betaE_prime hc _)
    (by rw [← hi', ← hib, hend1, hend2])
  rw [← hi', ← hib] at this
  omega


include hc hg hq in
/-- **The chain rule in `A`, identified with `β_n`.** -/
theorem chainA_step
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (i : ℕ) {k0 j : ℕ} (hK : k0 ≤ n + j)
    (hfzx : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hE0 : betaE ξ n 0 < (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hE1 : betaE ξ n (i + 1) < (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0) (endId (shiftSeq ξ 0) (n + jbeta ξ n (i + 1)) false)) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) (n + j))
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
      (2 * betaE ξ n (i + 1)) y) :
    y = 2 * betaE ξ n i + 1 := by
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hbS : 2 * betaE ξ n (i + 1) < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by omega
  have hfz' : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) (n + j)).vt (2 * betaE ξ n (i + 1))) := by
    rw [vt_betaE_tail hc hE1]; exact hfz
  obtain ⟨i0, hi0⟩ := betaE_hat hc 0
  have he0C : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n := by
    rw [← hi0]; exact betaE_prime hc 0
  have he0S : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) <
      2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by rw [← hi0]; omega
  have he0v : (stageN (shiftSeq ξ 0) (n + j)).vt
      (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
    rw [← hi0, vt_betaE_tail hc hE0, betaE_zero_tail hc, ← endId_false_eq']
  have hyl : y < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by
    obtain ⟨_, _, _, h, _, _⟩ := hy; exact h
  have hvt := StageNext.vt_eq hS hy hbS
  rw [vt_betaE_tail hc hE1] at hvt
  rcases chain_A hc hg hq hW hJ hside hP hUL hK hfzx hbS hfz' (betaE_hat hc (i + 1))
    (betaE_prime hc (i + 1)) he0C he0S he0v hq0S hy with ⟨hodd, ⟨i2, hi2⟩, hP2⟩ | hroot
  · obtain ⟨m, hm⟩ := shared_betaE hc (i := i2) (by rw [← hi2]; exact hP2)
    have hym : y / 2 = betaE ξ n m := by rw [hi2, hm]
    have hlt : y / 2 < (stageN (shiftSeq ξ 0) (n + j)).E.length := by omega
    have hyO : y = 2 * (y / 2) + 1 := by omega
    have hh : (stageN (shiftSeq ξ 0) (n + j)).vt y = endId (shiftSeq ξ 0) (n + jbeta ξ n m) true := by
      rw [hyO, ← vt_betaE_head hc (K := n + j) (by rw [← hym]; exact hlt), hym]
    rw [hh] at hvt
    have := (endId_beta_iff hc m (i + 1) true false).1 hvt
    simp only [betaVi, ite_true, Bool.false_eq_true, ite_false] at this
    have hmi : m = i := by omega
    rw [hyO, hym, hmi]
  · exfalso
    have h1 : edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (q 0)) false = some (endId (shiftSeq ξ 0) n false) := hP.1
    have h2 := edgeEnd_eq (shiftSeq ξ 0) hq0S false
    rw [h1] at h2
    have h3 : (stageN (shiftSeq ξ 0) (n + j)).vt y = endId (shiftSeq ξ 0) n false := by
      rw [hroot, vt_fwd]; simpa using (Option.some.inj h2).symm
    rw [h3, ← betaE_zero_tail hc] at hvt
    have := (endId_beta_iff hc (i + 1) 0 false false).1 hvt.symm
    simp [betaVi] at this

end Steps

end BipolarBusemann.Internal.Section4

end
