/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Regen
public import BipolarBusemann.Internal.Quadrant.Prop37Abs

/-!
# Prop 3.7, step 4: the conditional law of the past given `F_k` (packet G5; S37.4)

For the σ-algebra `F_k = qFilt hf k` and `S` a set of words,
`E[1_{ζ|[0,T_{m_k}) ∈ S} | F_k] = pastCond W k hf S (Ẑ(T_{m_k}), hf(past))` a.e. (`condExp_past`), where
`pastCond` is the normalised free-walk weight of the first-passage words with fixed endpoint
`Ẑ(T_{m_k})` and fixed value `hf` (`bg25:lem4.13`: the past is the free walk conditioned on `E(r)` and
`L(τ_r) = l`).  No `condDistrib`: the proof is the product formula `qT_regen` plus the abstract
fibre lemma `condExp_indicator_fiber`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

local instance : Nonempty Step := ⟨Step.east⟩

theorem seg_eq_of_mem_fixedCyl {w : List Step} {ζ : ℕ → Step} (hζ : ζ ∈ fixedCyl w) :
    Regen.seg ζ 0 w.length = w := by
  rw [Regen.seg_eq_iff]
  refine ⟨by simp, ?_⟩
  have : fixedCylAt 0 w = fixedCyl w := by
    ext ζ; rw [mem_fixedCylAt_iff, mem_fixedCyl_iff]; simp
  rwa [this]

/-- Two distinct admissible past words with the same endpoint have disjoint events
`cyl u ∩ B_{|u|}` (a strict running minimum of `R̂` cannot occur twice at the same level). -/
theorem disjoint_pastEvents {k : ℕ} {u u' : List Step} (hu : PastOKw k u) (hu' : PastOKw k u')
    (hz : wordVec u = wordVec u') (hne : u ≠ u') :
    Disjoint (fixedCyl u ∩ quadB u.length) (fixedCyl u' ∩ quadB u'.length) := by
  have aux : ∀ {a b : List Step}, PastOKw k b → wordVec a = wordVec b → a.length < b.length →
      ∀ ζ, ζ ∈ fixedCyl a → ζ ∈ fixedCyl b → False := by
    intro a b hb hab hlt ζ ha hb'
    have h1 := (PastOK_iff_of_mem hb').2 hb
    have hA : ζ ∈ quadA b.length := by
      rcases h1.1 with h0 | h0
      · omega
      · exact h0.2
    have := hA a.length hlt
    rw [ZwalkN_eq_wordVec_of_mem hb', ZwalkN_eq_wordVec_of_mem ha, ← hab] at this
    omega
  rw [Set.disjoint_left]
  rintro ζ ⟨h1, -⟩ ⟨h2, -⟩
  rcases lt_trichotomy u.length u'.length with h | h | h
  · exact aux hu' hz h ζ h1 h2
  · apply hne
    have e1 := seg_eq_of_mem_fixedCyl h1
    have e2 := seg_eq_of_mem_fixedCyl h2
    rw [h] at e1
    exact e1.symm.trans e2
  · exact aux hu hz.symm h ζ h2 h1

/-- Total weight of the admissible past words with a given `(endpoint, hf)` value. -/
def pastN (W : Weights) (k : ℕ) (hf : List Step → ℕ) (g : (ℤ × ℤ) × ℕ) : ℝ≥0∞ :=
  ∑' u : List Step, if (wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u then wNu W u else 0

/-- The normalised weight of the word `u` among the admissible words with the same `(endpoint, hf)`. -/
def pastP (W : Weights) (k : ℕ) (hf : List Step → ℕ) (u : List Step) : ℝ≥0∞ :=
  if PastOKw k u ∧ Lok u then wNu W u / pastN W k hf (wordVec u, hf u) else 0

/-- The conditional probability of the past word lying in `S`, given the value `g` of
`(Ẑ(T_{m_k}), hf(past))`. -/
def pastCond (W : Weights) (k : ℕ) (hf : List Step → ℕ) (S : Set (List Step))
    (g : (ℤ × ℤ) × ℕ) : ℝ≥0∞ :=
  ∑' u : List Step, if (wordVec u, hf u) = g ∧ u ∈ S then pastP W k hf u else 0

theorem pastN_le_one (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (k : ℕ)
    (hf : List Step → ℕ) (g : (ℤ × ℤ) × ℕ) : pastN W k hf g ≤ 1 := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  set I : Set (List Step) := {u | (wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u} with hI
  have hterm : ∀ u : List Step, (if (wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u then wNu W u else 0) =
      I.indicator (fun u => μ (fixedCyl u ∩ quadB u.length)) u := by
    intro u
    by_cases h : u ∈ I
    · rw [Set.indicator_of_mem h, if_pos (show (wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u from h)]
      rw [← fixedCyl_eq_list, quadrantLaw_cyl_inter_quadB W hμ u h.2.2]; rfl
    · rw [Set.indicator_of_notMem h, if_neg (show ¬((wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u) from h)]
  unfold pastN
  simp_rw [hterm]
  rw [← tsum_subtype I (fun u => μ (fixedCyl u ∩ quadB u.length))]
  rw [← measure_iUnion]
  · exact prob_le_one
  · intro a b hab
    refine disjoint_pastEvents a.2.2.1 b.2.2.1 ?_ (fun h => hab (Subtype.ext h))
    have := a.2.1; have := b.2.1
    exact (Prod.ext_iff.1 (a.2.1.trans b.2.1.symm)).1
  · intro a
    exact (measurableSet_fixedCyl _).inter (by
      rw [← Walk.Bset_Lstep_eq]; exact measurableSet_Bset _ _)

/-- The section of `H ⊂ (ℕ → Step) × (ℤ × ℤ) × ℕ` at the values `(z, h)`. -/
def secH (H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)) (z : ℤ × ℤ) (h : ℕ) : Set (ℕ → Step) :=
  {φ | (φ, z, h) ∈ H}

theorem measurableSet_secH {H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)} (hH : MeasurableSet H) (z : ℤ × ℤ)
    (h : ℕ) : MeasurableSet (secH H z h) :=
  (measurable_id.prodMk measurable_const) hH

theorem qPast_inter_preimage (hf : List Step → ℕ) (k : ℕ) (u : List Step)
    (H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)) :
    {ζ | qPast ζ k = u} ∩ qPhi hf k ⁻¹' H =
      {ζ | qT ζ k = u.length} ∩ fixedCyl u ∩ shiftN u.length ⁻¹' secH H (wordVec u) (hf u) := by
  ext ζ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, secH]
  constructor
  · rintro ⟨hq, hH⟩
    have hq' : Regen.seg ζ 0 (qT ζ k) = u := hq
    rw [Regen.seg_eq_iff] at hq'
    obtain ⟨h1, h2⟩ := hq'
    have hT : qT ζ k = u.length := by omega
    have hc : ζ ∈ fixedCyl u := by
      have : fixedCylAt 0 u = fixedCyl u := by
        ext ζ; rw [mem_fixedCylAt_iff, mem_fixedCyl_iff]; simp
      rwa [this] at h2
    refine ⟨⟨hT, hc⟩, ?_⟩
    simp only [qPhi, qFut] at hH
    rw [hT, ZwalkN_eq_wordVec_of_mem hc] at hH
    have : qPast ζ k = u := hq
    rw [this] at hH
    exact hH
  · rintro ⟨⟨hT, hc⟩, hH⟩
    have hq : qPast ζ k = u := by
      unfold qPast; rw [hT]; exact seg_eq_of_mem_fixedCyl hc
    refine ⟨hq, ?_⟩
    simp only [qPhi, qFut]
    rw [hT, ZwalkN_eq_wordVec_of_mem hc, hq]
    exact hH

theorem wordVec_qPast (ζ : ℕ → Step) (k : ℕ) : wordVec (qPast ζ k) = ZwalkN ζ (qT ζ k) := by
  have := ZwalkN_seg ζ (Nat.zero_le (qT ζ k))
  rw [this, ZwalkN_zero']; unfold qPast; simp

theorem cons_qPhi (hf : List Step → ℕ) (k : ℕ) (ζ : ℕ → Step) :
    (((qPhi hf k ζ).2.1, (qPhi hf k ζ).2.2) : (ℤ × ℤ) × ℕ) = (wordVec (qPast ζ k), hf (qPast ζ k)) := by
  simp only [qPhi, wordVec_qPast]

/-- The product formula for the past word, for a section of an arbitrary `H`. -/
theorem regen_past (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (hf : List Step → ℕ) (u : List Step) {H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)}
    (hH : MeasurableSet H) :
    μ ({ζ | qPast ζ k = u} ∩ qPhi hf k ⁻¹' H) =
      if PastOKw k u ∧ Lok u then
        wNu W u * μ (FutSet' (-(k : ℤ) - (wordVec u).2) ∩ secH H (wordVec u) (hf u)) else 0 := by
  rw [qPast_inter_preimage]
  exact qT_regen W hμ hk u (measurableSet_secH hH _ _)

theorem pastN_ne_top (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (k : ℕ)
    (hf : List Step → ℕ) (g : (ℤ × ℤ) × ℕ) : pastN W k hf g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pastN_le_one W hμ k hf g)

/-- Hypothesis `hA` of `condExp_indicator_fiber` for the past word. -/
theorem past_fiber (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (hf : List Step → ℕ) (u : List Step) {H : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)}
    (hH : MeasurableSet H) :
    μ ((fun ζ => qPast ζ k) ⁻¹' {u} ∩ qPhi hf k ⁻¹' H) =
      pastP W k hf u * μ (qPhi hf k ⁻¹' (H ∩ (fun ψ : (ℕ → Step) × (ℤ × ℤ) × ℕ => (ψ.2.1, ψ.2.2)) ⁻¹'
        {(wordVec u, hf u)})) := by
  set g : (ℤ × ℤ) × ℕ := (wordVec u, hf u) with hg
  set ζΓ : (ℕ → Step) × (ℤ × ℤ) × ℕ → (ℤ × ℤ) × ℕ := fun ψ => (ψ.2.1, ψ.2.2) with hζΓ
  set H' := H ∩ ζΓ ⁻¹' {g} with hH'
  have hζΓm : Measurable ζΓ :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hmeasΘ : MeasurableSet (ζΓ ⁻¹' {g}) := hζΓm (measurableSet_singleton g)
  have hH'm : MeasurableSet H' := hH.inter hmeasΘ
  set m := μ (FutSet' (-(k : ℤ) - (wordVec u).2) ∩ secH H (wordVec u) (hf u)) with hm
  -- the measure of `Φ⁻¹ H'` as a sum over past words
  have hpart : μ (qPhi hf k ⁻¹' H') = ∑' u' : List Step,
      μ ({ζ | qPast ζ k = u'} ∩ qPhi hf k ⁻¹' H') := by
    have : qPhi hf k ⁻¹' H' = ⋃ u' : List Step, ({ζ | qPast ζ k = u'} ∩ qPhi hf k ⁻¹' H') := by
      ext ζ; simp
    conv_lhs => rw [this]
    refine measure_iUnion ?_ ?_
    · intro a b hab
      refine Set.disjoint_left.2 fun ζ h1 h2 => hab ?_
      exact h1.1.symm.trans h2.1
    · intro u'
      exact (by
        have := (measurable_qPast k) (MeasurableSpace.measurableSet_top (s := {u'}))
        exact this.inter ((measurable_qPhi hf k) hH'm))
  have hterm : ∀ u' : List Step, μ ({ζ | qPast ζ k = u'} ∩ qPhi hf k ⁻¹' H') =
      if (wordVec u', hf u') = g ∧ PastOKw k u' ∧ Lok u' then wNu W u' * m else 0 := by
    intro u'
    by_cases hγ : (wordVec u', hf u') = g
    · have hset : secH H' (wordVec u') (hf u') = secH H (wordVec u) (hf u) := by
        ext φ
        simp only [secH, Set.mem_ofPred_eq, hH', Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, hζΓ]
        have h1 : wordVec u' = wordVec u := (Prod.ext_iff.1 hγ).1
        have h2 : hf u' = hf u := (Prod.ext_iff.1 hγ).2
        rw [h1, h2]
        exact and_iff_left hg.symm
      rw [regen_past W hμ hk hf u' hH'm, hset]
      have h1 : wordVec u' = wordVec u := (Prod.ext_iff.1 hγ).1
      rw [show (wordVec u').2 = (wordVec u).2 by rw [h1]]
      by_cases hP : PastOKw k u' ∧ Lok u'
      · rw [if_pos hP, if_pos ⟨hγ, hP⟩]
      · rw [if_neg hP, if_neg (fun h => hP h.2)]
    · rw [if_neg (fun h => hγ h.1)]
      refine measure_mono_null ?_ (measure_empty (μ := μ))
      rintro ζ ⟨hq, hH2⟩
      exfalso
      have := hH2.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hζΓ] at this
      have hq' : qPast ζ k = u' := hq
      have := cons_qPhi hf k ζ
      rw [hq'] at this
      exact hγ (this.symm.trans (by assumption))
  rw [hpart]
  simp_rw [hterm]
  have hsum : (∑' u' : List Step, if (wordVec u', hf u') = g ∧ PastOKw k u' ∧ Lok u' then
      wNu W u' * m else 0) = pastN W k hf g * m := by
    rw [pastN, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun u' => ?_
    by_cases h : (wordVec u', hf u') = g ∧ PastOKw k u' ∧ Lok u' <;> simp [h]
  have hpre : (fun ζ => qPast ζ k) ⁻¹' {u} = {ζ | qPast ζ k = u} := rfl
  rw [hsum, hpre, regen_past W hμ hk hf u hH]
  unfold pastP
  by_cases hP : PastOKw k u ∧ Lok u
  · rw [if_pos hP, if_pos hP]
    have hNle : wNu W u ≤ pastN W k hf g := by
      unfold pastN
      refine le_trans ?_ (ENNReal.le_tsum u)
      rw [if_pos ⟨rfl, hP⟩]
    by_cases h0 : wNu W u = 0
    · rw [h0]; simp
    · have hN0 : pastN W k hf g ≠ 0 := fun h => h0 (le_antisymm (h ▸ hNle) bot_le)
      have key : pastN W k hf g * (wNu W u / pastN W k hf g) = wNu W u := by
        rw [mul_comm]; exact ENNReal.div_mul_cancel hN0 (pastN_ne_top W hμ k hf g)
      show wNu W u * m = wNu W u / pastN W k hf g * (pastN W k hf g * m)
      calc wNu W u * m = m * (pastN W k hf g * (wNu W u / pastN W k hf g)) := by rw [key, mul_comm]
        _ = _ := by ring
  · rw [if_neg hP, if_neg hP]; simp

theorem pastP_sum_le (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (k : ℕ)
    (hf : List Step → ℕ) (g : (ℤ × ℤ) × ℕ) :
    (∑' u : List Step, if (wordVec u, hf u) = g then pastP W k hf u else 0) ≤ 1 := by
  calc (∑' u : List Step, if (wordVec u, hf u) = g then pastP W k hf u else 0)
      = ∑' u : List Step, (if (wordVec u, hf u) = g ∧ PastOKw k u ∧ Lok u then wNu W u else 0) *
          (pastN W k hf g)⁻¹ := by
        refine tsum_congr fun u => ?_
        by_cases h : (wordVec u, hf u) = g
        · by_cases hP : PastOKw k u ∧ Lok u
          · simp [pastP, h, hP, div_eq_mul_inv]
          · simp [pastP, h, hP]
        · simp [h]
    _ = pastN W k hf g * (pastN W k hf g)⁻¹ := by rw [ENNReal.tsum_mul_right]; rfl
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact ENNReal.div_self_le_one

/-- **Conditional law of the past given `F_k`** (kernel-free [BG25, Lemma 4.13]): for every set `S` of
words, `E[1_{ζ|[0,T_{m_k}) ∈ S} | F_k]` is the explicit function `pastCond` of `(Ẑ(T_{m_k}), hf(past))`. -/
theorem condExp_past (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (hf : List Step → ℕ) (S : Set (List Step)) :
    μ[((fun ζ => qPast ζ k) ⁻¹' S).indicator (fun _ => (1 : ℝ)) | qFilt hf k] =ᵐ[μ]
      fun ζ => (pastCond W k hf S ((qPhi hf k ζ).2.1, (qPhi hf k ζ).2.2)).toReal := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hζΓm : Measurable (fun ψ : (ℕ → Step) × (ℤ × ℤ) × ℕ => (ψ.2.1, ψ.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have h := condExp_indicator_fiber (measurable_qPhi hf k) (X := fun ζ => qPast ζ k)
    (fun b => (measurable_qPast k) (MeasurableSpace.measurableSet_top (s := {b})))
    (γ := fun u => (wordVec u, hf u)) hζΓm (pastP W k hf)
    (fun b H hH => past_fiber W hμ hk hf b hH) (fun g => by convert pastP_sum_le W hμ k hf g) S
  convert h using 5
  · rfl
  · simp only [pastCond]
    congr 1
    funext b
    congr

end BipolarBusemann.Internal.Quadrant

end
