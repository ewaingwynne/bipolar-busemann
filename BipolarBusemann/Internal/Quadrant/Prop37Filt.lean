/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Cut

/-!
# Prop 3.7, step 2: measurability and the σ-algebras `F_k` (packet G5; S37.3)

* `measurable_qT`: `T_{m_k}` is a measurable `ℕ`-valued function of the walk.
* `qPast ζ k = ζ|[0, T_{m_k})`, `qFut ζ k = θ_{T_{m_k}} ζ`, and
  `qPhi hf k ζ = (θ_{T_{m_k}} ζ, Ẑ(T_{m_k}), hf (qPast ζ k))`: the future walk, its starting point and an
  `ℕ`-valued function of the past word (the XDP length `XDP_M̂(λ̂_0^-, λ̂_{T_{m_k}}^-)` once `hf` is chosen).
* `qFilt hf k = σ(qPhi hf k)` is `F_k` of `bg25:eq4.9`; `qFilt_le`: it is a sub-σ-algebra.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

theorem measurable_sInf_nat_set {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Set Ω}
    (hP : ∀ n, MeasurableSet (P n)) : Measurable fun ζ => sInf {n | ζ ∈ P n} := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ζ => sInf {n | ζ ∈ P n}) ⁻¹' {n} =
      (P n ∩ ⋂ c ∈ Finset.range n, (P c)ᶜ) ∪ ({ζ | n = 0} ∩ ⋂ c, (P c)ᶜ) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : {n | ζ ∈ P n}.Nonempty
      · left
        have hm := Nat.sInf_mem hne
        rw [h] at hm
        exact ⟨hm, fun c hc hcP => by have := Nat.sInf_le (show c ∈ {n | ζ ∈ P n} from hcP); omega⟩
      · right
        have : ¬ ∃ c, ζ ∈ P c := fun ⟨c, hc⟩ => hne ⟨c, hc⟩
        refine ⟨?_, fun c hc => this ⟨c, hc⟩⟩
        rw [← h]; exact Nat.sInf_eq_zero.2 (Or.inr (Set.not_nonempty_iff_eq_empty.1 hne))
    · rintro (⟨hn, hlt⟩ | ⟨h0, hall⟩)
      · apply le_antisymm (Nat.sInf_le hn)
        by_contra hlt'
        push Not at hlt'
        have hm := Nat.sInf_mem (s := {n | ζ ∈ P n}) ⟨n, hn⟩
        exact hlt _ hlt' hm
      · have hne : ¬ {n | ζ ∈ P n}.Nonempty := fun ⟨c, hc⟩ => hall c hc
        rw [Nat.sInf_eq_zero.2 (Or.inr (Set.not_nonempty_iff_eq_empty.1 hne))]; simp [h0]
  rw [this]
  refine MeasurableSet.union ((hP n).inter ?_) (MeasurableSet.inter ?_ ?_)
  · exact Finset.measurableSet_biInter _ fun c _ => (hP c).compl
  · by_cases h : n = 0 <;> simp [h]
  · exact MeasurableSet.iInter fun c => (hP c).compl

theorem measurable_sSup_nat_set {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Set Ω}
    (hP : ∀ n, MeasurableSet (P n)) : Measurable fun ζ => sSup {n | ζ ∈ P n} := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ζ => sSup {n | ζ ∈ P n}) ⁻¹' {n} =
      (P n ∩ ⋂ c ∈ Set.Ioi n, (P c)ᶜ) ∪ ({ζ | n = 0} ∩
        ((⋂ c, (P c)ᶜ) ∪ ⋂ N, ⋃ c ∈ Set.Ioi N, P c)) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h
      by_cases hb : BddAbove {n | ζ ∈ P n}
      · by_cases hne : {n | ζ ∈ P n}.Nonempty
        · left
          have hm := Nat.sSup_mem hne hb
          rw [h] at hm
          exact ⟨hm, fun c hc hcP => by have := le_csSup hb hcP; omega⟩
        · right
          have : ∀ c, ¬ ζ ∈ P c := fun c hc => hne ⟨c, hc⟩
          refine ⟨?_, Or.inl this⟩
          rw [← h, Nat.sSup_def hb]
          have : ¬ ∃ c, ζ ∈ P c := fun ⟨c, hc⟩ => hne ⟨c, hc⟩
          simp [*]
      · right
        refine ⟨?_, Or.inr fun N => ?_⟩
        · rw [← h, Nat.sSup_of_not_bddAbove hb]
        · by_contra hcon
          push Not at hcon
          exact hb ⟨N, fun c hc => by
            by_contra hlt; push Not at hlt; exact hcon c hlt hc⟩
    · rintro (⟨hn, hgt⟩ | ⟨h0, hall | hunb⟩)
      · apply le_antisymm
        · apply csSup_le ⟨n, hn⟩
          intro c hc; by_contra hlt; push Not at hlt; exact hgt c hlt hc
        · exact le_csSup ⟨n, fun c hc => by
            by_contra hlt; push Not at hlt; exact hgt c hlt hc⟩ hn
      · have : {n | ζ ∈ P n} = ∅ := Set.eq_empty_of_forall_notMem fun c hc => hall c hc
        simp [this, h0]
      · have hb : ¬ BddAbove {n | ζ ∈ P n} := by
          rintro ⟨N, hN⟩
          obtain ⟨c, hc, hcP⟩ := hunb N
          have := hN hcP; omega
        rw [Nat.sSup_of_not_bddAbove hb]; simp [h0]
  rw [this]
  refine MeasurableSet.union ((hP n).inter ?_) (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.biInter (Set.to_countable _) fun c _ => (hP c).compl
  · by_cases h : n = 0 <;> simp [h]
  · refine MeasurableSet.union (MeasurableSet.iInter fun c => (hP c).compl) ?_
    exact MeasurableSet.iInter fun N =>
      MeasurableSet.biUnion (Set.to_countable _) fun c _ => hP c

local instance : Nonempty Step := ⟨Step.east⟩

theorem measurable_comp_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {N : Ω → ℕ}
    (hN : Measurable N) {g : ℕ → Ω → β} (hg : ∀ n, Measurable (g n)) :
    Measurable fun ζ => g (N ζ) ζ := by
  have : Measurable fun p : ℕ × Ω => g p.1 p.2 := measurable_from_prod_countable_right hg
  exact this.comp (hN.prodMk measurable_id)

theorem measurable_ZwalkN_p37 (n : ℕ) : Measurable fun ζ : ℕ → Step => ZwalkN ζ n := by
  unfold ZwalkN
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_from_top (f := fun s : Step => s.vec)).comp (measurable_pi_apply i)

theorem measurableSet_qCut (n : ℕ) : MeasurableSet {ζ : ℕ → Step | qCut ζ n} := by
  have : {ζ : ℕ → Step | qCut ζ n} = Gs Walk.Lstep Walk.Rstep n := by
    ext ζ; exact qCut_iff_mem_Gs ζ n
  rw [this]; exact measurableSet_Gs n

theorem measurable_qCutTime (m : ℕ) : Measurable fun ζ : ℕ → Step => qCutTime ζ m :=
  measurable_to_countable' fun n => measurableSet_qCutTime_eq m n

theorem measurable_qTauR (k : ℕ) : Measurable fun ζ : ℕ → Step => qTauR ζ k := by
  have hP : ∀ n, MeasurableSet {ζ : ℕ → Step | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)} := by
    intro n
    by_cases h : 1 ≤ n
    · simp only [h, true_and]
      exact (measurable_snd.comp (measurable_ZwalkN_p37 n)) (measurableSet_singleton _)
    · simp [h]
  exact measurable_sInf_nat_set (P := fun n => {ζ : ℕ → Step | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)}) hP

theorem measurable_qMk (k : ℕ) : Measurable fun ζ : ℕ → Step => qMk ζ k := by
  have hP : ∀ m, MeasurableSet {ζ : ℕ → Step | qCutTime ζ m ≤ qTauR ζ k} := fun m =>
    measurableSet_le (measurable_qCutTime m) (measurable_qTauR k)
  exact measurable_sSup_nat_set (P := fun m => {ζ : ℕ → Step | qCutTime ζ m ≤ qTauR ζ k}) hP

theorem measurable_qT (k : ℕ) : Measurable fun ζ : ℕ → Step => qT ζ k :=
  measurable_comp_nat (g := fun m ζ => qCutTime ζ m) (measurable_qMk k) measurable_qCutTime

/-- The past word `ζ|[0, T_{m_k})`. -/
def qPast (ζ : ℕ → Step) (k : ℕ) : List Step := Regen.seg ζ 0 (qT ζ k)

/-- The future walk `θ_{T_{m_k}} ζ`. -/
def qFut (ζ : ℕ → Step) (k : ℕ) : ℕ → Step := shiftN (qT ζ k) ζ

theorem measurable_qPast (k : ℕ) :
    @Measurable (ℕ → Step) (List Step) _ ⊤ fun ζ => qPast ζ k := by
  letI : MeasurableSpace (List Step) := ⊤
  refine measurable_to_countable' fun u => ?_
  have : (fun ζ : ℕ → Step => qPast ζ k) ⁻¹' {u} =
      {ζ | qT ζ k = u.length} ∩ {ζ | Regen.seg ζ 0 u.length = u} := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, qPast]
    constructor
    · intro h
      have hl : (Regen.seg ζ 0 (qT ζ k)).length = u.length := by rw [h]
      rw [Regen.length_seg] at hl
      refine ⟨by omega, ?_⟩
      have : qT ζ k = u.length := by omega
      rwa [this] at h
    · rintro ⟨h1, h2⟩
      rw [h1]; exact h2
  rw [this]
  exact ((measurable_qT k) (measurableSet_singleton _)).inter (Regen.measurableSet_seg_eq 0 _ _)

theorem measurable_qFut (k : ℕ) : Measurable fun ζ : ℕ → Step => qFut ζ k :=
  measurable_comp_nat (g := fun n ζ => shiftN n ζ) (measurable_qT k) fun n => measurable_shiftN n

theorem measurable_ZwalkN_qT (k : ℕ) : Measurable fun ζ : ℕ → Step => ZwalkN ζ (qT ζ k) :=
  measurable_comp_nat (g := fun n ζ => ZwalkN ζ n) (measurable_qT k) measurable_ZwalkN_p37

/-- The generating variable of `F_k`: the future walk, its starting point `Ẑ(T_{m_k})`, and a
function `hf` of the past word (the XDP length). -/
def qPhi (hf : List Step → ℕ) (k : ℕ) (ζ : ℕ → Step) : (ℕ → Step) × (ℤ × ℤ) × ℕ :=
  (qFut ζ k, ZwalkN ζ (qT ζ k), hf (qPast ζ k))

theorem measurable_qPhi (hf : List Step → ℕ) (k : ℕ) : Measurable (qPhi hf k) := by
  refine (measurable_qFut k).prodMk ((measurable_ZwalkN_qT k).prodMk ?_)
  letI : MeasurableSpace (List Step) := ⊤
  exact (measurable_from_top (f := hf)).comp (measurable_qPast k)

/-- `F_k = σ(θ_{T_{m_k}} ζ, Ẑ(T_{m_k}), hf(past))` (`bg25:eq4.9`). -/
def qFilt (hf : List Step → ℕ) (k : ℕ) : MeasurableSpace (ℕ → Step) :=
  MeasurableSpace.comap (qPhi hf k) inferInstance

theorem qFilt_le (hf : List Step → ℕ) (k : ℕ) : qFilt hf k ≤ (inferInstance : MeasurableSpace (ℕ → Step)) :=
  (measurable_qPhi hf k).comap_le

end BipolarBusemann.Internal.Quadrant

end
