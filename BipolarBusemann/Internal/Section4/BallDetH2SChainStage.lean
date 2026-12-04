module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SLaws
public import BipolarBusemann.Internal.Section4.BallDetH2RReach

/-!
# `h2`: the chain data at late stages (packet H2-rest, round 2)

* `beta_index_bound`: only finitely many vertices of `β_n` lie within distance `j` of the root vertex through the edges
  of a set `D` (they are frozen at one stage), so the chain edges meeting the radius-`j` reach have bounded index.
* `chainA_root`: the first return in `A` from the forward dart of the first edge of `β_n` is the root dart of `A`.
* `chain_at_stage`: for every `I` and all late stages, the first `I + 1` edges of `β_n` are present and in `A`, and
  `StageNext` chain rules hold in `C` and in `A` (the hypotheses of `chain_ident` and `chain_reach`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- **Bounded index of the chain edges near the root.**  Only finitely many vertices of `β_n` are within
distance `j` of the root vertex through the edges of `D`, since these vertices are frozen at some stage. -/
theorem beta_index_bound (hc : CmpCtx ξ n) (hGz : ZlGoodSeq (shiftSeq ξ 0)) (D : Set ℕ) (j : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, ∀ σ : Bool,
      BVf (shiftSeq ξ 0) D (endId (shiftSeq ξ 0) n false) j (endId (shiftSeq ξ 0) (n + jbeta ξ n m) σ) →
        m ≤ N := by
  have hxv : endId (shiftSeq ξ 0) n false < (stageN (shiftSeq ξ 0) n).nv := endId_lt_nv _ n
  obtain ⟨kz, hkz⟩ := bvf_frozen hGz.1 hGz.2 D hxv j
  set nv := (stageN (shiftSeq ξ 0) kz).nv
  have inj : ∀ σ : Bool, Function.Injective fun m => endId (shiftSeq ξ 0) (n + jbeta ξ n m) σ := by
    intro σ a b hab
    have := (endId_beta_iff hc a b σ σ).1 hab
    cases σ <;> simpa [betaVi] using this
  have fin : ∀ σ : Bool, {m | endId (shiftSeq ξ 0) (n + jbeta ξ n m) σ < nv}.Finite := fun σ =>
    (Set.finite_Iio nv).preimage ((inj σ).injOn)
  obtain ⟨N0, hN0⟩ := (fin false).bddAbove
  obtain ⟨N1, hN1⟩ := (fin true).bddAbove
  refine ⟨max N0 N1, fun m σ h => ?_⟩
  have hlt := (hkz _ h).1
  cases σ
  · exact le_trans (hN0 hlt) (le_max_left _ _)
  · exact le_trans (hN1 hlt) (le_max_right _ _)

theorem endId_true_lt_nv (ζ : ℕ → Step) (i : ℕ) : endId ζ i true < (stageN ζ i).nv := by
  have h := endId_eq_edge_ends ζ (le_refl i) true
  have hwf := (good_stageN ζ i).inv.wf
  have hmem : (stageN ζ i).edge (lamId ζ i) ∈ (stageN ζ i).E := by
    rw [KState.edge_def, List.getElem?_eq_getElem (lamId_lt ζ i)]; simp
  rw [h]; simpa using (hwf.vlt _ hmem).2

section Steps2
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **The root of `A` follows the forward dart of the first edge of `β_n`.** -/
theorem chainA_root
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {k0 j : ℕ} (hK : k0 ≤ n + j)
    (hfzx : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (hE0 : betaE ξ n 0 < (stageN (shiftSeq ξ 0) (n + j)).E.length)
    (hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length) {y : ℕ}
    (hy : StageNext (stageN (shiftSeq ξ 0) (n + j))
      (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
      (2 * betaE ξ n 0) y) :
    y = 2 * hatEdgeId ξ n (q 0) := by
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hbS : 2 * betaE ξ n 0 < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by omega
  have hfz' : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) (n + j)).vt (2 * betaE ξ n 0)) := by
    rw [vt_betaE_tail hc hE0, betaE_zero_tail hc, endId_false_eq']; exact hfzx
  obtain ⟨i0, hi0⟩ := betaE_hat hc 0
  have he0C : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n := by
    rw [← hi0]; exact betaE_prime hc 0
  have he0S : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) <
      2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by rw [← hi0]; omega
  have he0v : (stageN (shiftSeq ξ 0) (n + j)).vt
      (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
    rw [← hi0, vt_betaE_tail hc hE0, betaE_zero_tail hc, ← endId_false_eq']
  have hvt := StageNext.vt_eq hS hy hbS
  rw [vt_betaE_tail hc hE0] at hvt
  have hyl : y < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by
    obtain ⟨_, _, _, h, _, _⟩ := hy; exact h
  rcases chain_A hc hg hq hW hJ hside hP hUL hK hfzx hbS hfz' (betaE_hat hc 0)
    (betaE_prime hc 0) he0C he0S he0v hq0S hy with ⟨hodd, ⟨i2, hi2⟩, hP2⟩ | hroot
  · exfalso
    obtain ⟨m, hm⟩ := shared_betaE hc (i := i2) (by rw [← hi2]; exact hP2)
    have hym : y / 2 = betaE ξ n m := by rw [hi2, hm]
    have hlt : y / 2 < (stageN (shiftSeq ξ 0) (n + j)).E.length := by omega
    have hyO : y = 2 * (y / 2) + 1 := by omega
    have hh : (stageN (shiftSeq ξ 0) (n + j)).vt y = endId (shiftSeq ξ 0) (n + jbeta ξ n m) true := by
      rw [hyO, ← vt_betaE_head hc (K := n + j) (by rw [← hym]; exact hlt), hym]
    rw [hh] at hvt
    have := (endId_beta_iff hc m 0 true false).1 hvt
    simp [betaVi] at this
  · exact hroot

include hc hg hq in
/-- **The chain data at late stages (one walk).**  For every `I` and all late stages `n + j`: the first `I + 1`
edges of `β_n` are present and in `A`, and the chain rules of `C` and `A` (`chainC_step`, `chainA_step`,
`chainA_root`) hold as `StageNext` statements. -/
theorem chain_at_stage
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hGz : ZlGoodSeq (shiftSeq ξ 0)) (I : ℕ) :
    ∃ j0 : ℕ, ∀ j, j0 ≤ j →
      (∀ i, i ≤ I → betaE ξ n i < (stageN (shiftSeq ξ 0) (n + j)).E.length ∧ betaE ξ n i ∈ leftA ξ n q) ∧
      hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length ∧
      (∀ i, i < I → StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n)
        (2 * betaE ξ n i + 1) (2 * betaE ξ n (i + 1))) ∧
      (∀ i, i < I → StageNext (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q)
        (2 * betaE ξ n (i + 1)) (2 * betaE ξ n i + 1)) ∧
      StageNext (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) (2 * betaE ξ n 0)
        (2 * hatEdgeId ξ n (q 0)) := by
  obtain ⟨iq, hiq⟩ := (hq.2.1 0).1
  have hq0 : hatEdgeId ξ n (q 0) = lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) iq) := by
    rw [← hiq, hatEdgeId_lam]
  set K1 : ℕ := n + 1 + ∑ i ∈ Finset.range (I + 2), (jbeta ξ n i + 1) + jdict (shiftSeq ξ (n : ℤ)) iq with hK1
  have hsum : ∀ i, i ≤ I + 1 → jbeta ξ n i + 1 ≤ ∑ i ∈ Finset.range (I + 2), (jbeta ξ n i + 1) := fun i hi =>
    Finset.single_le_sum (f := fun i => jbeta ξ n i + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hKi : ∀ i, i ≤ I + 1 → n + jbeta ξ n i ≤ K1 := fun i hi => by have := hsum i hi; omega
  have hvt : ∀ i, i ≤ I + 1 → ∀ σ : Bool, endId (shiftSeq ξ 0) (n + jbeta ξ n i) σ < (stageN (shiftSeq ξ 0) K1).nv := by
    intro i hi σ
    have hm := stageN_nv_mono (shiftSeq ξ 0) (hKi i hi)
    cases σ
    · exact lt_of_lt_of_le (endId_lt_nv _ _) hm
    · exact lt_of_lt_of_le (endId_true_lt_nv _ _) hm
  have hxv : endId (shiftSeq ξ 0) n false < (stageN (shiftSeq ξ 0) K1).nv :=
    lt_of_lt_of_le (endId_lt_nv _ n) (stageN_nv_mono (shiftSeq ξ 0) (by omega))
  obtain ⟨kf, hkfK, hkf⟩ := p41_exists_fz_all hGz.1 hGz.2 K1
  refine ⟨kf + K1, fun j hj => ?_⟩
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hEi : ∀ i, i ≤ I + 1 → betaE ξ n i < (stageN (shiftSeq ξ 0) (n + j)).E.length := fun i hi =>
    lamId_lt_ext (shiftSeq ξ 0) (by have := hKi i hi; omega)
  have hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length := by
    rw [hq0]; exact lamId_lt_ext (shiftSeq ξ 0) (by omega)
  have hKf : kf ≤ n + j := by omega
  have hfzx : p41Fz (stageN (shiftSeq ξ 0) kf)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
    rw [← endId_false_eq']; exact hkf _ hxv
  have hmemA : ∀ i, betaE ξ n i ∈ leftA ξ n q := by
    intro i
    obtain ⟨i', hi'⟩ := betaE_hat hc i
    have := prime_hat_edge_mem hc hg hq (i := i') (by rw [← hi']; exact betaE_prime hc i)
    exact ⟨_, this, by rw [← hi']⟩
  refine ⟨fun i hi => ⟨hEi i (by omega), hmemA i⟩, hq0S, ?_, ?_, ?_⟩
  · intro i hi
    have hd : 2 * betaE ξ n i + 1 < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by
      have := hEi i (by omega); omega
    obtain ⟨y, hy⟩ := stageNext_exists hS hd (by rw [show (2 * betaE ξ n i + 1) / 2 = betaE ξ n i by omega]; exact betaE_prime hc i)
    have := chainC_step hc hg hq hW hJ hside i hKf (hEi i (by omega)) (hEi (i + 1) (by omega))
      (hkf _ (hvt i (by omega) true)) hy
    rw [← this]; exact hy
  · intro i hi
    have hd : 2 * betaE ξ n (i + 1) < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by
      have := hEi (i + 1) (by omega); omega
    obtain ⟨y, hy⟩ := stageNext_exists hS hd (by rw [show (2 * betaE ξ n (i + 1)) / 2 = betaE ξ n (i + 1) by omega]; exact hmemA _)
    have := chainA_step hc hg hq hW hJ hside hP hUL i hKf hfzx (hEi 0 (by omega)) (hEi (i + 1) (by omega))
      hq0S (hkf _ (hvt (i + 1) (by omega) false)) hy
    rw [← this]; exact hy
  · have hd : 2 * betaE ξ n 0 < 2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by
      have := hEi 0 (by omega); omega
    obtain ⟨y, hy⟩ := stageNext_exists hS hd (by rw [show (2 * betaE ξ n 0) / 2 = betaE ξ n 0 by omega]; exact hmemA _)
    have := chainA_root hc hg hq hW hJ hside hP hUL hKf hfzx (hEi 0 (by omega)) hq0S hy
    rw [← this]; exact hy

end Steps2

end BipolarBusemann.Internal.Section4

end
