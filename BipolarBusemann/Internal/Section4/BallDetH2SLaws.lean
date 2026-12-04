module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SChain
public import BipolarBusemann.Internal.Section4.BallDetH2Wrap
public import BipolarBusemann.Internal.Section4.BallDetBetaLawP
public import BipolarBusemann.Internal.Section4.Lemma45BallHat

/-!
# `h2`: the rotation laws of the glued restriction at late stages (packet H2-rest, round 2)

* `leftA ξ n q`: the closed left side of `q` in `M(ẑ)`, read in `M_{0,∞}` (abbreviation).
* `sideReachId_fz`: the darts of the radius-`R` reach of a restriction rooted at a dart of vertex `v0` are at frozen
  vertices once `BVf` is frozen.
* `laws_stage`: **`Lfwd`, `LinA`, `LinC` of `restrPartIso_glue2`** (the first returns of the stage to `C = PrimeEdges`,
  to `A = leftA` and to `C ∪ A`) on the radius-`R` reaches of the two pieces, for all late stages `n + j`; from
  `beta_law_fwd`, `beta_law_inA_all`, `beta_law_inC` and the frozen thresholds `bvf_frozen`.  The root of `C` is the
  forward dart of the first edge of `β_n` (`betaE ξ n 0`), the root of `A` is `2 * hatEdgeId ξ n (q 0)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- the closed left side of `q` in `M(ẑ)`, read in `M_{0,∞}` -/
abbrev leftA (ξ : ℤ → Step) (n : ℕ) (q : ℕ → ℕ) : Set ℕ :=
  hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true

/-- the vertices of the radius-`R` reach of a restriction rooted at a dart of vertex `v0` are frozen -/
theorem sideReachId_fz {ζ : ℕ → Step} {k k0 R ρ v0 d : ℕ} {D X : Set ℕ}
    (hρ : (stageN ζ k).vt ρ = v0) (hfz : ∀ v, BVf ζ D v0 R v → p41Fz (stageN ζ k0) v)
    (h : SideReachId (stageN ζ k) D X ρ R d) : p41Fz (stageN ζ k0) ((stageN ζ k).vt d) := by
  obtain ⟨N, A, K, x, hx, rfl⟩ := h
  exact hfz _ (ksub_reach_bvf K hρ R x hx)

theorem bvf_self {ζ : ℕ → Step} (D : Set ℕ) (v0 : ℕ) : ∀ j, BVf ζ D v0 j v0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => exact Or.inl ih

theorem leftA_hat (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q) {e : ℕ} (h : e ∈ leftA ξ n q) :
    ∃ i, e = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) := by
  obtain ⟨eh, heh, rfl⟩ := h
  obtain ⟨i, rfl⟩ := sideEdges_active hg hq true eh heh
  exact ⟨i, rfl⟩

section Laws
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

theorem vt_rootA {K : ℕ}
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) K).E.length) :
    (stageN (shiftSeq ξ 0) K).vt (2 * hatEdgeId ξ n (q 0)) = endId (shiftSeq ξ 0) n false := by
  have h1 : edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (q 0)) false = some (endId (shiftSeq ξ 0) n false) := hP.1
  have h2 := edgeEnd_eq (shiftSeq ξ 0) hq0S false
  rw [h1] at h2
  rw [vt_fwd]; simpa using (Option.some.inj h2).symm

include hc hg hq in
/-- **The rotation laws `Lfwd`, `LinA`, `LinC` of the glued restriction, on the radius-`R` reaches of the
pieces, in all late stages.** -/
theorem laws_stage
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    (hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot,
      L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    (hGz : ZlGoodSeq (shiftSeq ξ 0)) (R : ℕ) :
    ∃ j0 : ℕ, ∀ j, j0 ≤ j →
      (∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n)
          (2 * betaE ξ n 0) R d → d / 2 ∈ leftA ξ n q → d % 2 = 0 → ∀ y,
          StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) d y →
          StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) d y) ∧
      (∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅
          (2 * hatEdgeId ξ n (q 0)) R d → ¬ (d / 2 ∈ PrimeEdges ξ n ∧ d % 2 = 0) → ∀ y,
          StageNext (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) d y →
          StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) d y) ∧
      (∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n)
          (2 * betaE ξ n 0) R d → d / 2 ∉ leftA ξ n q → ∀ y,
          StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) d y →
          (y ≠ 2 * betaE ξ n 0 →
            StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) d y) ∧
          (y = 2 * betaE ξ n 0 →
            StageNext (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) d
              (2 * hatEdgeId ξ n (q 0)))) := by
  have hxv : endId (shiftSeq ξ 0) n false < (stageN (shiftSeq ξ 0) n).nv := endId_lt_nv _ n
  obtain ⟨kC, hkC⟩ := bvf_frozen hGz.1 hGz.2 (PrimeEdges ξ n) hxv R
  obtain ⟨kA, hkA⟩ := bvf_frozen hGz.1 hGz.2 (leftA ξ n q) hxv R
  obtain ⟨i0, hi0⟩ := betaE_hat hc 0
  obtain ⟨iq, hiq⟩ := (hq.2.1 0).1
  have hq0 : hatEdgeId ξ n (q 0) = lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) iq) := by
    rw [← hiq, hatEdgeId_lam]
  refine ⟨max (max kC kA) (max (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq)), fun j hj => ?_⟩
  have hkCj : kC ≤ n + j := by have := le_max_left (max kC kA) (max (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq)); have := le_max_left kC kA; omega
  have hkAj : kA ≤ n + j := by have := le_max_left (max kC kA) (max (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq)); have := le_max_right kC kA; omega
  have hbj : jbeta ξ n 0 ≤ j := by have := le_max_right (max kC kA) (max (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq)); have := le_max_left (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq); omega
  have hqj : jdict (shiftSeq ξ (n : ℤ)) iq ≤ j := by have := le_max_right (max kC kA) (max (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq)); have := le_max_right (jbeta ξ n 0) (jdict (shiftSeq ξ (n : ℤ)) iq); omega
  have hE0 : betaE ξ n 0 < (stageN (shiftSeq ξ 0) (n + j)).E.length :=
    lamId_lt_ext (shiftSeq ξ 0) (show n + jbeta ξ n 0 ≤ n + j by omega)
  have hq0S : hatEdgeId ξ n (q 0) < (stageN (shiftSeq ξ 0) (n + j)).E.length := by
    rw [hq0]; exact lamId_lt_ext (shiftSeq ξ 0) (show n + jdict (shiftSeq ξ (n : ℤ)) iq ≤ n + j by omega)
  have hρC : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * betaE ξ n 0) = endId (shiftSeq ξ 0) n false := by
    rw [vt_betaE_tail hc hE0, betaE_zero_tail hc]
  have hρA := vt_rootA hP hq0S
  have hfzx : p41Fz (stageN (shiftSeq ξ 0) kC)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
    rw [← endId_false_eq']; exact hkC _ (bvf_self _ _ _)
  have he0C : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ∈ PrimeEdges ξ n := by
    rw [← hi0]; exact betaE_prime hc 0
  have he0S : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) <
      2 * (stageN (shiftSeq ξ 0) (n + j)).E.length := by rw [← hi0]; omega
  have he0v : (stageN (shiftSeq ξ 0) (n + j)).vt
      (2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0)) =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := by
    rw [← hi0, hρC, ← endId_false_eq']
  refine ⟨?_, ?_, ?_⟩
  · intro d hd hdA hev y hy
    have hl := hd.lt
    exact beta_law_fwd hc (leftA ξ n q) hkCj hl.1 (sideReachId_fz hρC hkC hd) hl.2
      (leftA_hat hg hq hdA) hev hy
  · intro d hd hnsh y hy
    have hl := hd.lt
    exact beta_law_inA_all hc hg hq hW hJ hside hkAj hl.1 (sideReachId_fz hρA hkA hd) hl.2 hnsh hy
  · intro d hd hdA y hy
    have hl := hd.lt
    have := beta_law_inC hc hg hq hW hJ hside hP hUL hkCj hfzx hl.1 (sideReachId_fz hρC hkC hd) hl.2 hdA
      he0C he0S he0v hq0S hy
    rw [← hi0] at this
    exact this

end Laws

end BipolarBusemann.Internal.Section4

end
