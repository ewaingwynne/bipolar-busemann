/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Filt

/-!
# Prop 3.7, step 3: the product formula for the past word at `T_{m_k}` (packet G5; S37.4)

For a word `w` (`n = |w|`), `k ≥ 1` and measurable `H` (a future event),
`μ({T_{m_k} = n} ∩ cyl w ∩ θ_n⁻¹ H) = 1[PastOKw k w ∧ L̂-ok] · ν(w) · μ(FutSet' c ∩ H)`,
`c = -k - R̂(w)` (`qT_regen`): kernel-free form of [BG25, Lemma 4.13] (the past is the free walk
restricted to the first-passage words, independent of the future).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

local instance : Nonempty Step := ⟨Step.east⟩

/-- The future condition without the `L̂ ≥ 0` clause. -/
def FutSet' (c : ℤ) : Set (ℕ → Step) := {ζ | ∀ i, qCut ζ i → (ZwalkN ζ i).2 < c}

theorem FutSet_eq (c : ℤ) :
    FutSet c = {ζ | ∀ i, 0 ≤ (ZwalkN ζ i).1} ∩ FutSet' c := rfl

theorem measurableSet_FutSet' (c : ℤ) : MeasurableSet (FutSet' c) := by
  have : FutSet' c = ⋂ i, ({ζ | qCut ζ i}ᶜ ∪ {ζ | (ZwalkN ζ i).2 < c}) := by
    ext ζ
    simp only [FutSet', Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    exact forall_congr' fun i => imp_iff_not_or
  rw [this]
  refine MeasurableSet.iInter fun i => (measurableSet_qCut i).compl.union ?_
  exact measurableSet_lt (measurable_snd.comp (measurable_ZwalkN_p37 i)) measurable_const

/-- the step sequence of a word (junk `east` beyond the end). -/
def wordSeq (w : List Step) : ℕ → Step := fun i => w.getD i Step.east

/-- The past condition of a word. -/
def PastOKw (k : ℕ) (w : List Step) : Prop := PastOK k w.length (wordSeq w)

/-- The `L̂`-admissibility of a word. -/
def Lok (w : List Step) : Prop := ∀ j ≤ w.length, 0 ≤ (partSum w j).1

/-- The free-walk weight `∏ ν(w_i)`. -/
def wNu (W : Weights) (w : List Step) : ℝ≥0∞ := (w.map fun s => W.nu {s}).prod

theorem ZwalkN_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) :
    ZwalkN ζ n = ZwalkN ζ' n := by
  unfold ZwalkN
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem ZwalkN_congr_le {ζ ζ' : ℕ → Step} {n j : ℕ} (h : ∀ i < n, ζ i = ζ' i) (hj : j ≤ n) :
    ZwalkN ζ j = ZwalkN ζ' j := ZwalkN_congr fun i hi => h i (by omega)

theorem quadA_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) :
    ζ ∈ quadA n ↔ ζ' ∈ quadA n := by
  simp only [quadA, Set.mem_ofPred_eq]
  rw [ZwalkN_congr h]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [ZwalkN_congr_le h hj.le]

theorem PastOK_congr {k n : ℕ} {ζ ζ' : ℕ → Step} (h : ∀ i < n, ζ i = ζ' i) :
    PastOK k n ζ ↔ PastOK k n ζ' := by
  unfold PastOK
  rw [ZwalkN_congr h, quadA_congr h]

theorem wordSeq_mem (w : List Step) : wordSeq w ∈ fixedCyl w := by
  rw [mem_fixedCyl_iff]
  intro i hi
  rw [wordSeq, List.getD_eq_getElem _ _ hi]

theorem PastOK_iff_of_mem {k : ℕ} {w : List Step} {ζ : ℕ → Step} (hζ : ζ ∈ fixedCyl w) :
    PastOK k w.length ζ ↔ PastOKw k w := by
  rw [mem_fixedCyl_iff] at hζ
  have h2 := (mem_fixedCyl_iff w _).1 (wordSeq_mem w)
  exact PastOK_congr fun i hi => (hζ i hi).trans (h2 i hi).symm

theorem ZwalkN_eq_wordVec_of_mem {w : List Step} {ζ : ℕ → Step} (hζ : ζ ∈ fixedCyl w) :
    ZwalkN ζ w.length = wordVec w := by
  have h := ZwalkN_seg ζ (Nat.zero_le w.length)
  have e : Regen.seg ζ 0 w.length = w := by
    rw [Regen.seg_eq_iff]
    refine ⟨by simp, ?_⟩
    have : fixedCylAt 0 w = fixedCyl w := by
      ext ζ; rw [mem_fixedCylAt_iff, mem_fixedCyl_iff]; simp
    rwa [this]
  rw [h, e, ZwalkN_zero']; simp

theorem fixedCyl_eq_list (w : List Step) :
    {ζ : ℕ → Step | ∀ i (h : i < w.length), ζ i = w[i]} = fixedCyl w := by
  ext ζ; rw [mem_fixedCyl_iff]; rfl

/-- **Product formula for the past at `T_{m_k}`** (kernel-free [BG25, Lemma 4.13]). -/
theorem qT_regen (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (w : List Step) {H : Set (ℕ → Step)} (hH : MeasurableSet H) :
    μ ({ζ | qT ζ k = w.length} ∩ fixedCyl w ∩ shiftN w.length ⁻¹' H) =
      if PastOKw k w ∧ Lok w then
        wNu W w * μ (FutSet' (-(k : ℤ) - (wordVec w).2) ∩ H) else 0 := by
  have hcylμ : ¬ Lok w → μ (fixedCyl w) = 0 := by
    intro hl
    have := hμ w
    rw [fixedCyl_eq_list] at this
    rw [this, if_neg]
    simpa [Lok] using hl
  have hgood := ae_qT_eq_iff W hμ
  have hL := ae_L_nonneg W hμ
  have hmeasA := (measurableSet_FutSet' (-(k : ℤ) - (wordVec w).2)).inter hH
  by_cases hP : PastOKw k w
  · by_cases hl : Lok w
    · rw [if_pos ⟨hP, hl⟩]
      have hae : ({ζ | qT ζ k = w.length} ∩ fixedCyl w ∩ shiftN w.length ⁻¹' H : Set (ℕ → Step))
          =ᵐ[μ] (fixedCyl w ∩ quadB w.length ∩
            shiftN w.length ⁻¹' (FutSet' (-(k : ℤ) - (wordVec w).2) ∩ H)) := by
        filter_upwards [hgood, hL] with ζ h1 h2
        apply eq_iff_iff.2
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hq, hc⟩, hH'⟩
          have h3 := (h1 k hk w.length).1 hq
          rw [ZwalkN_eq_wordVec_of_mem hc] at h3
          exact ⟨⟨hc, (quadB_iff_shift ζ _).2 h3.2.1⟩, h3.2.2, hH'⟩
        · rintro ⟨⟨hc, hB⟩, hF, hH'⟩
          refine ⟨⟨(h1 k hk w.length).2 ⟨(PastOK_iff_of_mem hc).2 hP, ?_⟩, hc⟩, hH'⟩
          rw [ZwalkN_eq_wordVec_of_mem hc]
          exact ⟨(quadB_iff_shift ζ _).1 hB, hF⟩
      rw [measure_congr hae, quad_regen_cyl W hμ w hmeasA, ← fixedCyl_eq_list,
        quadrantLaw_cyl_inter_quadB W hμ w hl]
      rfl
    · rw [if_neg (fun h => hl h.2)]
      refine measure_mono_null ?_ (hcylμ hl)
      exact fun ζ hζ => hζ.1.2
  · rw [if_neg (fun h => hP h.1)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hgood] with ζ h1 hζ
    obtain ⟨⟨hq, hc⟩, -⟩ := hζ
    exact hP ((PastOK_iff_of_mem hc).1 ((h1 k hk w.length).1 hq).1)

end BipolarBusemann.Internal.Quadrant

end
