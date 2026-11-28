module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanLink

/-!
# The two sides of `β_n^L ∪ β_n` are disjoint (packet B2b, Jordan fact, part 5)

Preliminaries: the cut `{j > m}` of Lemma 2.13 (`cut_straddle`), unboundedness of the times along `β_n`,
and the alignment of the tail of `β_{t'}^L` with `β_n^L`.
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

section
variable {ξ : ℤ → Step}

open Classical in
/-- The face set `{j > m}` has coboundary `pathTimes ξ m` (Lemma 2.13). -/
theorem cut_straddle (hO : OscZ ξ) (m e f g : ℤ) (hf : faceLeftOf ξ e = some f)
    (hg : faceRightOf ξ e = some g) :
    ((if m < f then (1 : ZMod 2) else 0) + (if m < g then 1 else 0)) =
      if e ∈ pathTimes ξ m then 1 else 0 := by
  have hs := straddle_iff hO m e f g hf hg
  obtain ⟨h1, h2, -, -⟩ := time_dictionary hf hg
  by_cases hmg : m < g
  · have hmf : m < f := by omega
    have : e ∉ pathTimes ξ m := fun h => by have := hs.mpr h; omega
    simp [hmg, hmf, this, CharTwo.add_self_eq_zero]
  · by_cases hmf : m < f
    · have : e ∈ pathTimes ξ m := hs.mp ⟨by omega, hmf⟩
      simp [hmg, hmf, this]
    · have : e ∉ pathTimes ξ m := fun h => by have := hs.mpr h; omega
      simp [hmg, hmf, this]

theorem jEdge_unbounded (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ) (h : Sub213 ξ n)
    (M : ℤ) (i0 : ℕ) : ∃ k : ℕ, i0 ≤ k ∧ M < jEdge ξ n k := by
  by_contra hc
  push Not at hc
  have hlow : ∀ k : ℕ, n ≤ jEdge ξ n k := by
    intro k
    have := jEdge_nonneg hV n (m := (k : ℤ)) (by omega)
    rw [Int.toNat_natCast] at this
    exact betaV_ge hO hV hA h k _ this
  have hmap : ∀ k ∈ Finset.Ico i0 (i0 + (M - n).toNat + 2), jEdge ξ n k ∈ Finset.Icc n M := by
    intro k hk
    have := hc k (Finset.mem_Ico.mp hk).1
    exact Finset.mem_Icc.mpr ⟨hlow k, this⟩
  have hinj : Set.InjOn (fun k : ℕ => jEdge ξ n k) (Finset.Ico i0 (i0 + (M - n).toNat + 2) : Set ℕ) := by
    intro a _ b _ hab
    have := jEdge_inj hO hV n hA hab
    omega
  have := Finset.card_le_card_of_injOn _ hmap hinj
  simp only [Nat.card_Ico, Int.card_Icc] at this
  omega

/-- The `i`-th edge (from `i = 0`) of `β_m^L`. -/
noncomputable def alphaE (ξ : ℤ → Step) (m : ℤ) (i : ℕ) : ℤ :=
  (betaL ξ m (Nat.succPNat i)).getD 0

theorem alphaE_spec (hO : OscZ ξ) (m : ℤ) (i : ℕ) :
    betaL ξ m (Nat.succPNat i) = some (alphaE ξ m i) := by
  obtain ⟨t, ht⟩ := bdy_B4 ξ hO m (Nat.succPNat i)
  simp only [alphaE, ht]; rfl

/-- The tail of `β_{t'}^L` coincides with `β_n^L`, read backwards from the edge `κ` of `β_n^L ∪ β_n`. -/
theorem tail_align (hO : OscZ ξ) (hV : VertexExh ξ) (n t' : ℤ) (hnt : n ≤ t') (κ : ℕ)
    (hκ : 1 ≤ κ) :
    ∃ p q : ℕ, ∀ i : ℕ, alphaE ξ t' (p + i) = jEdge ξ n ((κ : ℤ) - 1 - ((q : ℤ) + i)) := by
  obtain ⟨kA, hiff, -⟩ := betaL_segment hO hV hnt
  obtain ⟨j, t, h1, h2⟩ := (hiff ⟨kA + 1, by omega⟩).mpr (by simp)
  obtain ⟨j0, rfl⟩ := exists_succPNat j
  refine ⟨kA, κ - 1 + (j0 + 1), fun i => ?_⟩
  have hj : betaL ξ n (Nat.succPNat (j0 + i)) = some (jEdge ξ n ((κ : ℤ) - 1 - (((κ - 1 + (j0 + 1) : ℕ) : ℤ) + i))) := by
    have := jEdge_neg hO n (m := (κ : ℤ) - 1 - (((κ - 1 + (j0 + 1) : ℕ) : ℤ) + i)) (by omega)
    have e : (-((κ : ℤ) - 1 - (((κ - 1 + (j0 + 1) : ℕ) : ℤ) + i))).toNat - 1 = j0 + i := by omega
    rw [e] at this
    exact this
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hα : betaL ξ t' (Nat.succPNat (kA + 0)) = some t := by
      have : Nat.succPNat (kA + 0) = ⟨kA + 1, by omega⟩ := PNat.eq (by simp)
      rw [this]; exact h1
    have hβ := hj
    have : Nat.succPNat (j0 + 0) = Nat.succPNat j0 := rfl
    rw [add_zero] at hβ
    have h3 : betaL ξ n (Nat.succPNat j0) = some t := h2
    rw [h3] at hβ
    have := Option.some.inj hβ
    have hα' := alphaE_spec hO t' (kA + 0)
    rw [hα] at hα'
    simpa using (Option.some.inj hα').symm.trans (by simpa using this)
  · obtain ⟨ip, hip⟩ : ∃ ip : ℕ+, (ip : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have h1' : betaL ξ t' (Nat.succPNat kA) = some t := h1
    have ht := betaL_tail_eq ξ h1' h2 ip
    have e1 : Nat.succPNat kA + ip = Nat.succPNat (kA + i) :=
      PNat.eq (by rw [PNat.add_coe, hip]; simp; omega)
    have e2 : Nat.succPNat j0 + ip = Nat.succPNat (j0 + i) :=
      PNat.eq (by rw [PNat.add_coe, hip]; simp; omega)
    rw [e1, e2] at ht
    have hα := alphaE_spec hO t' (kA + i)
    rw [ht, hj] at hα
    exact (Option.some.inj hα).symm

theorem alphaE_inj (hA : PAcyclic ξ) (hO : OscZ ξ) (m : ℤ) {i j : ℕ}
    (h : alphaE ξ m i = alphaE ξ m j) : i = j := by
  have h1 := alphaE_spec hO m i
  have h2 := alphaE_spec hO m j
  rw [h] at h1
  exact betaL_inj hA h1 h2

theorem jEdge_ge (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ) (h : Sub213 ξ n)
    (k : ℕ) : n ≤ jEdge ξ n k := by
  have := jEdge_nonneg hV n (m := (k : ℤ)) (by omega)
  rw [Int.toNat_natCast] at this
  exact betaV_ge hO hV hA h k _ this

open Classical in
/-- Core of the Jordan fact: the two faces of an edge of `β_n^L ∪ β_n` are not joined by a chain of
face adjacencies crossing edges off `β_n^L ∪ β_n`. -/
theorem jordan_core (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ) (h213 : Sub213 ξ n)
    {t f g : ℤ} (ht : t ∈ betaLSet ξ n ∪ betaVSet ξ n) (hf : faceLeftOf ξ t = some f)
    (hg : faceRightOf ξ t = some g) :
    ¬ ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ betaLSet ξ n ∪ betaVSet ξ n) ∧
      ∀ F : ℤ → ZMod 2, CutInv ξ S F → F f = F g := by
  rintro ⟨S, hS, hSF⟩
  obtain ⟨i0, hi0⟩ := (mem_jEdge_range hO hV n).mp ht
  set M : ℤ := (t.natAbs : ℤ) + ∑ s ∈ S, (s.natAbs : ℤ) with hM
  have hsM : ∀ s ∈ S, s ≤ M := by
    intro s hs
    have : (s.natAbs : ℤ) ≤ ∑ s ∈ S, (s.natAbs : ℤ) :=
      Finset.single_le_sum (f := fun s : ℤ => (s.natAbs : ℤ)) (fun _ _ => by positivity) hs
    have := Int.le_natAbs (a := s)
    omega
  have htM : t ≤ M := by
    have : (0 : ℤ) ≤ ∑ s ∈ S, (s.natAbs : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have := Int.le_natAbs (a := t)
    omega
  obtain ⟨κ, hκ0, hκM⟩ := jEdge_unbounded hO hV hA n h213 M (i0.toNat + 1)
  set t' := jEdge ξ n κ with ht'
  have hκ1 : 1 ≤ κ := by omega
  have hnt : n ≤ t' := jEdge_ge hO hV hA n h213 κ
  obtain ⟨p, q, hpq⟩ := tail_align hO hV n t' hnt κ hκ1
  set α : ℕ → ℤ := alphaE ξ t' with hα
  set β : ℕ → ℤ := fun i => jEdge ξ n ((κ : ℤ) - 1 - i) with hβ
  have hPβ : ∀ i, β i ∈ betaLSet ξ n ∪ betaVSet ξ n :=
    fun i => (mem_jEdge_range hO hV n).mpr ⟨_, rfl⟩
  have hβinj : ∀ i j, β i = β j → i = j := by
    intro i j hij
    have := jEdge_inj hO hV n hA hij
    omega
  have hαinj : ∀ i j, α i = α j → i = j := fun i j h => alphaE_inj hA hO t' h
  have htail : ∀ i, α (p + i) = β (q + i) := fun i => by
    have := hpq i
    simpa [hα, hβ] using this
  set c : Finset ℤ := symmDiff ((Finset.range p).image α) ((Finset.range q).image β) with hc
  -- chain structure
  have hαchain : ∀ i, Quot.mk (Glue ξ) (α (i + 1), true) = Quot.mk (Glue ξ) (α i, false) := by
    intro i
    have h1 := alphaE_spec hO t' (i + 1)
    rw [betaL_succ', alphaE_spec hO t' i] at h1
    exact leftInPlane_vtx (by simpa using h1)
  have hβchain : ∀ i, Quot.mk (Glue ξ) (β i, false) = Quot.mk (Glue ξ) (β (i + 1), true) := by
    intro i
    simp only [hβ]
    rw [jEdge_tail hO hV n, jEdge_head hO hV n]
    congr 1
    push_cast; ring
  have hstart : Quot.mk (Glue ξ) (α 0, true) = Quot.mk (Glue ξ) (β 0, true) := by
    have h1 : leftInPlane ξ t' false = some (α 0) := alphaE_spec hO t' 0
    rw [leftInPlane_vtx h1]
    simp only [hβ]
    rw [jEdge_head hO hV n]
    show Quot.mk (Glue ξ) (jEdge ξ n κ, false) = _
    rw [jEdge_tail hO hV n]
    congr 1
    push_cast; ring
  have hend : Quot.mk (Glue ξ) (α p, true) = Quot.mk (Glue ξ) (β q, true) := by
    have := htail 0
    simpa using congrArg (fun e => Quot.mk (Glue ξ) (e, true)) this
  have hEven : EvenAt ξ c := by
    intro x
    exact even_symmDiff_chains (fun e => Quot.mk (Glue ξ) (e, true))
      (fun e => Quot.mk (Glue ξ) (e, false)) α β p q (fun i => Quot.mk (Glue ξ) (α i, true))
      (fun i => Quot.mk (Glue ξ) (β i, true))
      (fun i _ => ⟨rfl, (hαchain i).symm⟩) (fun i _ => ⟨rfl, hβchain i ▸ rfl⟩)
      (fun i _ j _ h => hαinj i j h) (fun i _ j _ h => hβinj i j h) hstart hend x
  obtain ⟨G, hG⟩ := plane_cut_exists hV hEven (insert t S)
  -- membership facts
  have hAmem : ∀ e, e ∈ betaLSet ξ t' ↔ ∃ i, α i = e := by
    intro e
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨i, rfl⟩ := exists_succPNat k
      have := alphaE_spec hO t' i
      rw [hk] at this
      exact ⟨i, (Option.some.inj this).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Nat.succPNat i, alphaE_spec hO t' i⟩
  have hsplitA : ∀ e, (∃ i, α i = e) ↔ (∃ i < p, α i = e) ∨ (∃ i, β (q + i) = e) := by
    intro e
    constructor
    · rintro ⟨i, hi⟩
      by_cases hip : i < p
      · exact Or.inl ⟨i, hip, hi⟩
      · right
        refine ⟨i - p, ?_⟩
        rw [← htail, show p + (i - p) = i by omega, hi]
    · rintro (⟨i, -, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, hi⟩
      · exact ⟨p + i, by rw [htail, hi]⟩
  have hsplitB : ∀ e, (∃ i, β i = e) ↔ (∃ i < q, β i = e) ∨ (∃ i, β (q + i) = e) := by
    intro e
    constructor
    · rintro ⟨i, hi⟩
      by_cases hiq : i < q
      · exact Or.inl ⟨i, hiq, hi⟩
      · right
        refine ⟨i - q, ?_⟩
        rw [show q + (i - q) = i by omega, hi]
    · rintro (⟨i, -, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, hi⟩
      · exact ⟨q + i, hi⟩
  have hcmem : ∀ e, e ∈ c ↔ ¬((∃ i < p, α i = e) ↔ (∃ i < q, β i = e)) := by
    intro e
    simp only [hc, Finset.mem_symmDiff, Finset.mem_image, Finset.mem_range]
    generalize (∃ a < p, α a = e) = X
    generalize (∃ a < q, β a = e) = Y
    tauto
  have hiii : ∀ e, (∃ i < p, α i = e) → ¬ ∃ i, β (q + i) = e := by
    rintro e ⟨i, hip, hi⟩ ⟨i', hi'⟩
    have : α i = α (p + i') := by rw [htail, hi, hi']
    have := hαinj _ _ this
    omega
  have hiv : ∀ e, (∃ i < q, β i = e) → ¬ ∃ i, β (q + i) = e := by
    rintro e ⟨i, hiq, hi⟩ ⟨i', hi'⟩
    have := hβinj _ _ (hi.trans hi'.symm)
    omega
  have ht'P : t' ∈ betaLSet ξ n ∪ betaVSet ξ n := (mem_jEdge_range hO hV n).mpr ⟨_, rfl⟩
  have hβP' : ∀ i e, β (q + i) = e → e ∈ betaLSet ξ n ∪ betaVSet ξ n := fun i e h => h ▸ hPβ _
  -- (M1) edges of the chain
  have hM1 : ∀ s ∈ S, (s ∈ pathTimes ξ t' ↔ s ∈ c) := by
    intro s hs
    have hsP := hS s hs
    have hsM' := hsM s hs
    have hB : ¬ ∃ i < q, β i = s := by
      rintro ⟨i, -, hi⟩; exact hsP (hi ▸ hPβ i)
    have hAs : (∃ i, α i = s) ↔ ∃ i < p, α i = s := by
      rw [hsplitA]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact h
        · exact absurd (hβP' i s hi) hsP
      · exact Or.inl
    constructor
    · intro hmem
      rcases hmem with h | h | ⟨k, hk⟩
      · exact absurd (h ▸ ht'P) hsP
      · rw [hcmem]
        intro hiff
        exact hB (hiff.mp (hAs.mp ((hAmem s).mp h)))
      · have := betaR_gt hO t' k s hk
        omega
    · intro hcs
      rw [hcmem] at hcs
      have X : ∃ i < p, α i = s := by
        by_contra hX
        exact hcs (iff_of_false hX hB)
      exact Or.inr (Or.inl ((hAmem s).mpr (hAs.mpr X)))
  -- (M2) the edge t
  have hM2 : t ∈ pathTimes ξ t' ↔ t ∉ c := by
    have htt' : t < t' := by omega
    have hpt_iff : t ∈ pathTimes ξ t' ↔ ∃ i, α i = t := by
      constructor
      · intro hmem
        rcases hmem with h | h | ⟨k, hk⟩
        · omega
        · exact (hAmem t).mp h
        · have := betaR_gt hO t' k t hk
          omega
      · intro h
        exact Or.inr (Or.inl ((hAmem t).mpr h))
    have hti : ∃ i, β i = t := by
      refine ⟨(κ - 1 - i0).toNat, ?_⟩
      simp only [hβ]
      rw [← hi0]
      congr 1
      omega
    rw [hpt_iff, hcmem, not_not]
    rcases (hsplitB t).mp hti with hq | htl
    · have hnt2 := hiv t hq
      have hsp : (∃ i, α i = t) ↔ ∃ i < p, α i = t := by
        rw [hsplitA]
        constructor
        · rintro (h | ⟨i, hi⟩)
          · exact h
          · exact absurd ⟨i, hi⟩ hnt2
        · exact Or.inl
      rw [hsp]
      exact ⟨fun hX => iff_of_true hX hq, fun hiff => hiff.mpr hq⟩
    · have h3 := hiii t
      have hX : ¬ ∃ i < p, α i = t := fun h => h3 h htl
      have hY : ¬ ∃ i < q, β i = t := fun h => hiv t h htl
      exact ⟨fun _ => iff_of_false hX hY, fun _ => (hsplitA t).mpr (Or.inr htl)⟩
  -- the cut
  set F' : ℤ → ZMod 2 := fun j => (if t' < j then (1 : ZMod 2) else 0) + G j with hF'
  have hsum : ∀ e f' g' : ℤ, faceLeftOf ξ e = some f' → faceRightOf ξ e = some g' → e ∈ insert t S →
      F' f' + F' g' = (if e ∈ pathTimes ξ t' then (1 : ZMod 2) else 0) + (if e ∈ c then 1 else 0) := by
    intro e f' g' hf' hg' he
    rw [← cut_straddle hO t' e f' g' hf' hg', ← hG e he f' g' hf' hg']
    simp only [hF']
    ring
  have hinv : CutInv ξ S F' := by
    intro s hs f' g' hf' hg'
    have := hsum s f' g' hf' hg' (Finset.mem_insert_of_mem hs)
    have h0 : F' f' + F' g' = 0 := by
      rw [this, if_congr (hM1 s hs) rfl rfl]
      exact CharTwo.add_self_eq_zero _
    exact (CharTwo.add_eq_zero.mp h0)
  have h1 := hSF F' hinv
  have h2 := hsum t f g hf hg (Finset.mem_insert_self _ _)
  rw [h1] at h2
  rw [CharTwo.add_self_eq_zero] at h2
  by_cases hmem : t ∈ pathTimes ξ t'
  · have hnc := hM2.mp hmem
    simp [hmem, hnc] at h2
  · have hc' : t ∈ c := by
      by_contra hnc
      exact hmem (hM2.mpr hnc)
    simp [hmem, hc'] at h2

/-- **The Jordan fact for `β_n^L ∪ β_n`**: the faces on its left and on its right are disjoint. -/
theorem jordan_disjoint (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ)
    (h213 : Sub213 ξ n) :
    Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)) := by
  classical
  refine Set.disjoint_left.mpr fun f hL hR => ?_
  obtain ⟨t1, ht1, j1, hj1, hr1⟩ := hL
  obtain ⟨t2, ht2, j2, hj2, hr2⟩ := hR
  obtain ⟨i1, hi1⟩ := (mem_jEdge_range hO hV n).mp ht1
  obtain ⟨i2, hi2⟩ := (mem_jEdge_range hO hV n).mp ht2
  obtain ⟨l2, hl2⟩ := faceLeftOf_exists hV t2
  obtain ⟨S1, hS1, hF1⟩ := chain_finite hr1
  obtain ⟨S2, hS2, hF2⟩ := chain_finite hr2
  obtain ⟨S3, hS3, hF3⟩ := jordan_left_link_all hO hV hA n i2 i1
  refine jordan_core hO hV hA n h213 ht2 hl2 hj2 ⟨S1 ∪ S2 ∪ S3, ?_, fun F hinv => ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS1 s h
      · exact hS2 s h
    · exact hS3 s h
  · have e1 := hF1 F (fun s hs => hinv s (by simp [hs]))
    have e2 := hF2 F (fun s hs => hinv s (by simp [hs]))
    have e3 := hF3 F (fun s hs => hinv s (by simp [hs])) l2 j1 (by rw [hi2]; exact hl2)
      (by rw [hi1]; exact hj1)
    rw [e3, e1, e2]

end

open MeasureTheory in
/-- **Jordan fact, almost surely for all `n`**: `hJ` of `lemma42_second_of_jordan`. -/
theorem jordan_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
        (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W,
    lemma_2_13_submap W] with ξ hO hV hP h213 n
  exact jordan_disjoint hO hV (pAcyclic_of_paths ξ hP.2.2) n (h213 n)

end BipolarBusemann

end
