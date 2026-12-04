module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SPieces
public import BipolarBusemann.Internal.Section4.BallDetH2RGlued
public import BipolarBusemann.Internal.Section4.BallDetH2RGlue
public import BipolarBusemann.Internal.Section4.BallDetH2RIdent
public import BipolarBusemann.Internal.Section4.BallDetH2RReach

/-!
# `h2`: the pair construction (packet H2-rest, round 2, gaps 3, 4 and the iso part of gap 5)

* `H2Walk left X ξ n q`: the pointwise data of one walk at a west time `n`, `q` a most-left geodesic in `M(ẑ)`: the
  context `CmpCtx`, bead regularity, the geodesic `ι ∘ q`, the west-time structure, the Jordan fact, the identity
  `SideEdgesHalf = PrimeEdges ∪ ι '' …` of clause 2, long upper-left lists, regularity of `ζ₀`, and the ball
  identity `qSideMap = ballOfSub ζ₀ (ι '' closed left side of q) ∅ (ι q₀)`.  Non-vacuity: `H2Walk` holds almost
  surely at all west times (`BallDetH2SFinal.h2walk_of_good`).
* `h2_pair_iso`: **the pair construction.**  If the pieces `PrimeEdges` (with the flags `betaFlags`) and `ι '' left
  side` of two walks have equal ball classes, then for every radius `r` the restrictions of the late stages of
  `M_{0,∞}` to `PrimeEdges ∪ ι '' left side` are related by a partial isomorphism of radius `r`.  The radius `R` of
  the isomorphisms of the pieces is chosen from the walks: `I` bounds the `β`-index of the shared darts in the glued
  reach of radius `r + 1` and in the radius-`R₀` reaches of the other walk (`beta_index_bound`), `R = r + I + 3`.
  The proof is `restrPartIso_glue2w` with `laws_stage`, `chain_at_stage`, `chain_ident`, `chain_reach`,
  `glued_reach_bound`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

variable {ξ ξ' : ℤ → Step} {n n' : ℕ}

/-- **The pointwise data of one walk at a west time** (the hypotheses of the chain rules and of the laws). -/
structure H2Walk (left : Bool) (X : XDPKind) (ξ : ℤ → Step) (n : ℕ) (q : ℕ → ℕ) : Prop where
  hc : CmpCtx ξ n
  hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))
  hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q
  hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n]
  hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
    f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False
  hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
    PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true
  hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i))
  hUL : ∀ L : ℕ, ∀ᶠ a in Filter.atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length
  hGz : ZlGoodSeq (shiftSeq ξ 0)
  hball : qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0 =
    ballOfSub (shiftSeq ξ 0) (leftA ξ n q) ∅ (hatEdgeId ξ n (q 0))

theorem H2Walk.hW1 {left X q} (W : H2Walk left X ξ n q) : (stageN (shiftSeq ξ 0) n).UL.length = 1 := by
  rw [W.hW]; rfl

theorem H2Walk.root_edge {left X q} (W : H2Walk left X ξ n q) :
    edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ n (q 0)) false = some (endId (shiftSeq ξ 0) n false) := W.hP.1

theorem H2Walk.root_mem {left X q} (W : H2Walk left X ξ n q) : hatEdgeId ξ n (q 0) ∈ leftA ξ n q :=
  ⟨q 0, mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩), rfl⟩

/-- **The pair construction.** -/
theorem h2_pair_iso {left : Bool} {X : XDPKind} {q q' : ℕ → ℕ}
    (W : H2Walk left X ξ n q) (W' : H2Walk left X ξ' n' q')
    (hC : ∃ c, ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ n) (betaFlags ξ n) (betaE ξ n 0) = some c ∧
      ballOfSub (shiftSeq ξ' 0) (PrimeEdges ξ' n') (betaFlags ξ' n') (betaE ξ' n' 0) = some c)
    (hA : ∃ c, ballOfSub (shiftSeq ξ 0) (leftA ξ n q) ∅ (hatEdgeId ξ n (q 0)) = some c ∧
      ballOfSub (shiftSeq ξ' 0) (leftA ξ' n' q') ∅ (hatEdgeId ξ' n' (q' 0)) = some c) (r : ℕ) :
    ∃ K0 K0' : ℕ, ∀ k, K0 ≤ k → ∀ k', K0' ≤ k' → ∃ f : ℕ → ℕ,
      RestrPartIso r (stageN (shiftSeq ξ 0) k) (stageN (shiftSeq ξ' 0) k') (PrimeEdges ξ n ∪ leftA ξ n q) ∅
        (PrimeEdges ξ' n' ∪ leftA ξ' n' q') ∅ (2 * hatEdgeId ξ n (q 0)) (2 * hatEdgeId ξ' n' (q' 0)) f := by
  classical
  obtain ⟨NG, hNG⟩ := beta_index_bound W.hc W.hGz (PrimeEdges ξ n ∪ leftA ξ n q) (r + 1)
  obtain ⟨NA', hNA'⟩ := beta_index_bound W'.hc W'.hGz (leftA ξ' n' q') (r + (NG + 1) + 2)
  obtain ⟨NC', hNC'⟩ := beta_index_bound W'.hc W'.hGz (PrimeEdges ξ' n') (r + (NG + 1) + 2)
  set I := max NG (max NA' NC') with hI
  have hNGI : NG ≤ I := le_max_left _ _
  have hNAI : NA' ≤ I := (le_max_left _ _).trans (le_max_right _ _)
  have hNCI : NC' ≤ I := (le_max_right _ _).trans (le_max_right _ _)
  set R := r + (I + 1) + 2 with hR
  obtain ⟨kC, kC', hCiso⟩ := exists_restrPartIso_uniform hC.choose_spec.1 hC.choose_spec.2 R
  obtain ⟨kA, kA', hAiso⟩ := exists_restrPartIso_uniform hA.choose_spec.1 hA.choose_spec.2 R
  obtain ⟨jL, hLaws⟩ := laws_stage W.hc W.hg W.hq W.hW W.hJ W.hside W.hP W.hUL W.hGz R
  obtain ⟨jL', hLaws'⟩ := laws_stage W'.hc W'.hg W'.hq W'.hW W'.hJ W'.hside W'.hP W'.hUL W'.hGz R
  obtain ⟨jc, hch⟩ := chain_at_stage W.hc W.hg W.hq W.hW W.hJ W.hside W.hP W.hUL W.hGz I
  obtain ⟨jc', hch'⟩ := chain_at_stage W'.hc W'.hg W'.hq W'.hW W'.hJ W'.hside W'.hP W'.hUL W'.hGz I
  have hxv : endId (shiftSeq ξ 0) n false < (stageN (shiftSeq ξ 0) n).nv := endId_lt_nv _ n
  obtain ⟨kz, hkz⟩ := bvf_frozen W.hGz.1 W.hGz.2 (leftA ξ n q) hxv R
  refine ⟨n + max (max (max jL jc) (max kC kA)) kz, n' + max (max jL' jc') (max kC' kA'), fun k hk k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', k' = n' + j' := ⟨k' - n', by omega⟩
  have hmax : max (max (max jL jc) (max kC kA)) kz ≤ j := by omega
  have hmax' : max (max jL' jc') (max kC' kA') ≤ j' := by omega
  simp only [max_le_iff] at hmax hmax'
  obtain ⟨⟨⟨hjL, hjc⟩, hkC, hkA⟩, hkz'⟩ := hmax
  obtain ⟨⟨hjL', hjc'⟩, hkC', hkA'⟩ := hmax'
  obtain ⟨fC, hfC⟩ := hCiso (n + j) (by omega) (n' + j') (by omega)
  obtain ⟨fA, hfA⟩ := hAiso (n + j) (by omega) (n' + j') (by omega)
  have SpC := restrSpec_of_restrPartIso hfC
  have SpA := restrSpec_of_restrPartIso hfA
  have hS := good_stageN (shiftSeq ξ 0) (n + j)
  have hS' := good_stageN (shiftSeq ξ' 0) (n' + j')
  obtain ⟨Lfwd, LinA, LinC⟩ := hLaws j hjL
  obtain ⟨Lfwd', LinA', LinC'⟩ := hLaws' j' hjL'
  obtain ⟨hE, hq0S, hCc, hAc, hA0⟩ := hch j hjc
  obtain ⟨hE', hq0S', hCc', hAc', hA0'⟩ := hch' j' hjc'
  have hρA : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * hatEdgeId ξ n (q 0)) = endId (shiftSeq ξ 0) n false :=
    vt_rootA W.hP hq0S
  have hρA' : (stageN (shiftSeq ξ' 0) (n' + j')).vt (2 * hatEdgeId ξ' n' (q' 0)) = endId (shiftSeq ξ' 0) n' false :=
    vt_rootA W'.hP hq0S'
  have hρC : (stageN (shiftSeq ξ 0) (n + j)).vt (2 * betaE ξ n 0) = endId (shiftSeq ξ 0) n false := by
    rw [vt_betaE_tail W.hc (hE 0 (Nat.zero_le _)).1, betaE_zero_tail W.hc]
  have hρC' : (stageN (shiftSeq ξ' 0) (n' + j')).vt (2 * betaE ξ' n' 0) = endId (shiftSeq ξ' 0) n' false := by
    rw [vt_betaE_tail W'.hc (hE' 0 (Nat.zero_le _)).1, betaE_zero_tail W'.hc]
  have hrC : SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n)
      (2 * betaE ξ n 0) 0 (2 * betaE ξ n 0) :=
    sideReachId_root' hS ⟨by have := (hE 0 (Nat.zero_le _)).1; omega,
      by rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact betaE_prime W.hc 0⟩
  have hrA : SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅ (2 * hatEdgeId ξ n (q 0)) 0
      (2 * hatEdgeId ξ n (q 0)) :=
    sideReachId_root' hS ⟨by omega, by rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact W.root_mem⟩
  have hrG : SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) 0 (2 * hatEdgeId ξ n (q 0)) :=
    sideReachId_root' hS ⟨by omega, by rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact Or.inr W.root_mem⟩
  have hreach := chain_reach hS hrC hrA (fun i => betaE ξ n i) I rfl hCc hAc hA0
    (fun i hi => ⟨by have := (hE i hi).1; omega, (hE i hi).2⟩)
  have hid := chain_ident hS' SpC SpA (fun i => betaE ξ n i) (fun i => betaE ξ' n' i) I rfl rfl hCc hCc' hAc hAc'
    hA0 hA0' (fun i hi => (hreach i hi).1.mono (by omega)) (fun i hi => (hreach i hi).2.1.mono (by omega))
    (fun i hi => (hreach i hi).2.2.1.mono (by omega))
    (fun i hi => ⟨by have := (hE' i hi).1; omega, (hE' i hi).2⟩)
  -- the shared darts of the glued ball are chain darts of bounded index
  have hshared_idx : ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) (r + 1) d → d / 2 ∈ PrimeEdges ξ n → d / 2 ∈ leftA ξ n q →
      ∃ m, m ≤ NG ∧ d / 2 = betaE ξ n m := by
    intro d hd hdC hdA
    obtain ⟨i2, hi2⟩ := leftA_hat W.hg W.hq hdA
    obtain ⟨m, hm⟩ := shared_betaE W.hc (i := i2) (by rw [← hi2]; exact hdC)
    have hdm : d / 2 = betaE ξ n m := hi2.trans hm
    exact ⟨m, shared_index_of_reach W.hc hρA hNG hd hdm, hdm⟩
  have hshared : ∀ B, NG + 1 ≤ B → ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j))
      (PrimeEdges ξ n ∪ leftA ξ n q) ∅ (2 * hatEdgeId ξ n (q 0)) (r + 1) d → d / 2 ∈ PrimeEdges ξ n →
      d / 2 ∈ leftA ξ n q →
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅ (2 * hatEdgeId ξ n (q 0)) B d ∧
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n) (2 * betaE ξ n 0) B d := by
    intro B hB d hd hdC hdA
    obtain ⟨m, hmN, hdm⟩ := hshared_idx d hd hdC hdA
    have hmI : m ≤ I := hmN.trans hNGI
    have hl := hd.lt
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · have : d = 2 * betaE ξ n m := by omega
      rw [this]
      exact ⟨(hreach m hmI).2.2.1.mono (by omega), (hreach m hmI).1.mono (by omega)⟩
    · have : d = 2 * betaE ξ n m + 1 := by omega
      rw [this]
      exact ⟨(hreach m hmI).2.2.2.mono (by omega), (hreach m hmI).2.1.mono (by omega)⟩
  have hglue0 := glued_reach_bound (B := NG + 1) (R := R) (by omega) hrA hrG (hshared (NG + 1) le_rfl)
    Lfwd LinA LinC
  have hglue1 := glued_reach_R1 (B := I + 1) (R := R) (by omega) hrA hrG (hshared (I + 1) (by omega))
    Lfwd LinA LinC
  -- shared darts of the second stage near the root
  have hdartC : ∀ m, m ≤ I → ∀ ε, ε ≤ 1 → fC (2 * betaE ξ n m + ε) = 2 * betaE ξ' n' m + ε := by
    intro m hm ε hε
    obtain ⟨a, b, -, -⟩ := hid m hm
    interval_cases ε
    · exact a
    · exact b
  have hdartA : ∀ m, m ≤ I → ∀ ε, ε ≤ 1 → fA (2 * betaE ξ n m + ε) = 2 * betaE ξ' n' m + ε := by
    intro m hm ε hε
    obtain ⟨-, -, a, b⟩ := hid m hm
    interval_cases ε
    · exact a
    · exact b
  have hchainRA : ∀ m, m ≤ I → ∀ ε, ε ≤ 1 → SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) R (2 * betaE ξ n m + ε) := by
    intro m hm ε hε
    interval_cases ε
    · exact (hreach m hm).2.2.1.mono (by omega)
    · exact (hreach m hm).2.2.2.mono (by omega)
  have hchainRC : ∀ m, m ≤ I → ∀ ε, ε ≤ 1 → SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n)
      (betaFlags ξ n) (2 * betaE ξ n 0) R (2 * betaE ξ n m + ε) := by
    intro m hm ε hε
    interval_cases ε
    · exact (hreach m hm).1.mono (by omega)
    · exact (hreach m hm).2.1.mono (by omega)
  have hagree : ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) (r + 1) d →
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n) (2 * betaE ξ n 0) R d →
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅ (2 * hatEdgeId ξ n (q 0)) R d →
      fC d = fA d := by
    intro d hG hdC hdA
    obtain ⟨m, hmN, hdm⟩ := hshared_idx d hG hdC.lt.2 hdA.lt.2
    have hmI : m ≤ I := hmN.trans hNGI
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · have : d = 2 * betaE ξ n m + 0 := by omega
      rw [this, hdartC m hmI 0 (by omega), hdartA m hmI 0 (by omega)]
    · have : d = 2 * betaE ξ n m + 1 := by omega
      rw [this, hdartC m hmI 1 (by omega), hdartA m hmI 1 (by omega)]
  have hR0 : r + 1 + (NG + 1) ≤ r + (NG + 1) + 2 := by omega
  have htA : ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) (r + 1) d →
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅ (2 * hatEdgeId ξ n (q 0)) R d →
      (fA d / 2 ∈ PrimeEdges ξ' n' ↔ d / 2 ∈ PrimeEdges ξ n) := by
    intro d hG hdA
    constructor
    · intro hC'
      have hdA2 := hdA.lt.2
      have h1 := (hglue0 (r + 1) le_rfl d hG).1 hdA2
      have h2 := RestrPartIso.reach hfA (j := r + 1 + (NG + 1)) (by omega) h1
      have h3 := h2.mono hR0
      have hmem := SpA.mem d hdA
      obtain ⟨i2, hi2⟩ := leftA_hat W'.hg W'.hq hmem.2
      obtain ⟨m', hm'⟩ := shared_betaE W'.hc (i := i2) (by rw [← hi2]; exact hC')
      have hdm' : fA d / 2 = betaE ξ' n' m' := hi2.trans hm'
      have hmI : m' ≤ I := (shared_index_of_reach W'.hc hρA' hNA' h3 hdm').trans hNAI
      have hinj : d = 2 * betaE ξ n m' + fA d % 2 := by
        apply SpA.inj d _ hdA (hchainRA m' hmI _ (by omega))
        rw [hdartA m' hmI _ (by omega)]
        omega
      have : d / 2 = betaE ξ n m' := by omega
      rw [this]; exact betaE_prime W.hc m'
    · intro hC
      obtain ⟨m, hmN, hdm⟩ := hshared_idx d hG hC hdA.lt.2
      have hmI : m ≤ I := hmN.trans hNGI
      have : fA d / 2 = betaE ξ' n' m := by
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · have hd0 : d = 2 * betaE ξ n m + 0 := by omega
          rw [hd0, hdartA m hmI 0 (by omega)]; omega
        · have hd0 : d = 2 * betaE ξ n m + 1 := by omega
          rw [hd0, hdartA m hmI 1 (by omega)]; omega
      rw [this]; exact betaE_prime W'.hc m
  have htC : ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n ∪ leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) (r + 1) d →
      SideReachId (stageN (shiftSeq ξ 0) (n + j)) (PrimeEdges ξ n) (betaFlags ξ n) (2 * betaE ξ n 0) R d →
      d / 2 ∉ leftA ξ n q → fC d / 2 ∉ leftA ξ' n' q' := by
    intro d hG hdC hnA hA'
    have hdC2 := hdC.lt.2
    have h1 := (hglue0 (r + 1) le_rfl d hG).2 hdC2
    have h2 := RestrPartIso.reach hfC (j := r + 1 + (NG + 1)) (by omega) h1
    have h3 := h2.mono hR0
    have hmem := SpC.mem d hdC
    obtain ⟨i2, hi2⟩ := leftA_hat W'.hg W'.hq hA'
    obtain ⟨m', hm'⟩ := shared_betaE W'.hc (i := i2) (by rw [← hi2]; exact hmem.2)
    have hdm' : fC d / 2 = betaE ξ' n' m' := hi2.trans hm'
    have hmI : m' ≤ I := (shared_index_of_reach W'.hc hρC' hNC' h3 hdm').trans hNCI
    have hinj : d = 2 * betaE ξ n m' + fC d % 2 := by
      apply SpC.inj d _ hdC (hchainRC m' hmI _ (by omega))
      rw [hdartC m' hmI _ (by omega)]
      omega
    have : d / 2 = betaE ξ n m' := by omega
    exact hnA (by rw [this]; exact betaE_leftA W.hc W.hg W.hq m')
  have hpresA : ∀ d, SideReachId (stageN (shiftSeq ξ 0) (n + j)) (leftA ξ n q) ∅
      (2 * hatEdgeId ξ n (q 0)) R d → ((stageN (shiftSeq ξ 0) (n + j)).E[d / 2]?.map ERec.missing) ≠ some true := by
    intro d hd hmiss
    have hl := hd.lt
    obtain ⟨i, hi⟩ := leftA_hat W.hg W.hq hl.2
    have hact : IsActiveEdge (shiftSeq ξ 0) (d / 2) := ⟨_, by rw [hi, hatEdgeId_lam]⟩
    have hfz := sideReachId_fz hρA hkz hd
    have hp := frozen_active_present (shiftSeq ξ 0) (by omega : kz ≤ n + j) hfz hl.1 rfl hact
    have := (edge_missing_iff hl.1).1 hmiss
    rw [hp] at this
    exact absurd this (by simp)
  exact ⟨_, KState.restrPartIso_glue2w hS hS' hfC hfA Lfwd LinA LinC Lfwd' LinA' LinC'
    (betaFlags_subset W.hc W.hg W.hq) (betaFlags_subset W'.hc W'.hg W'.hq) hglue1.1 hglue1.2
    hagree htA htC (fun d hd => RestrPartIso.reach hfA le_rfl hd) (fun d hd => RestrPartIso.reach hfC le_rfl hd) hpresA⟩

end BipolarBusemann.Internal.Section4

end
