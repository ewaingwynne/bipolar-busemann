/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.RegenIID
public import BipolarBusemann.Internal.Quadrant.Assembly
public import BipolarBusemann.Internal.Quadrant.StructureWalk

/-!
# Cut times, regeneration and i.i.d. bead segments of the quadrant walk (G2; S37.1-S37.2)

The generic results of `RegenCut`, `RegenLaw`, `RegenIID` (for `P̂₀` and the steps `Lstep`, `Rstep`)
are transported to an arbitrary quadrant law `μ` (`IsQuadrantLaw W 0 μ`, hence `μ = P̂₀`), and stated
for the frozen sets `quadA`, `quadB`.

* `qCutTime ζ m`: the `m`-th element of `{n ≥ 1 | ζ ∈ quadA n ∩ quadB n}`, `qCutTime ζ 0 = 0`.
* `ae_qCutTime_strictMono`, `ae_qCutTime_pos`; the index `qMk ζ k = max {m | T_m ≤ τ_k^R}` is a.s.
  finite and tends to infinity (`ae_tendsto_qMk`).
* `qCutTime_succ_eq_iff`, `qCutTime_succ_eq_inter`: `{T_{m+1} = n} = E_{m,n} ∩ B_n`.
* `quad_regen_cyl`, `quad_regen_cutTime`: regeneration.
* `quad_iid_product`, `quad_iid_words`, `quad_Z1_inter_shift`, `quad_iIndepFun`: i.i.d. segments.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

local instance : Nonempty Step := ⟨Step.east⟩

/-- The `m`-th cut time of the quadrant walk: the `m`-th `n ≥ 1` with `ζ ∈ A_n ∩ B_n`
(`qCutTime ζ 0 = 0`; junk value `0` if there are fewer than `m` of them). -/
def qCutTime (ζ : ℕ → Step) (m : ℕ) : ℕ :=
  Regen.cutTime Walk.Lstep Walk.Rstep ζ m

theorem mem_Gs_iff (ζ : ℕ → Step) (n : ℕ) :
    ζ ∈ Gs Walk.Lstep Walk.Rstep n ↔ 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n := by
  simp only [Gs, Set.mem_ofPred_eq, Walk.Aset_Rstep_eq, Walk.Bset_Lstep_eq]

theorem qCutTime_eq_nth (ζ : ℕ → Step) (m : ℕ) :
    qCutTime ζ (m + 1) = Nat.nth (fun n => 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n) m := by
  simp only [qCutTime, Regen.cutTime_succ, mem_Gs_iff]

theorem qCutTime_zero (ζ : ℕ → Step) : qCutTime ζ 0 = 0 := rfl

/-- A quadrant law is `P̂₀`. -/
theorem quadrantLaw_eq_Phat (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    μ = Phat W.nu Walk.Lstep 0 := by
  have hprob := isProbabilityMeasure_of_quadrantLaw W hμ
  exact (exists_unique_quadrantLaw W 0).unique ⟨hprob, hμ⟩
    ⟨inferInstance, Walk.isQuadrantLaw_Phat W 0⟩

theorem ae_infinite_Gs (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {n | ζ ∈ Gs Walk.Lstep Walk.Rstep n}.Infinite := by
  filter_upwards [ae_infinite_AB W hμ] with ζ hζ
  simpa only [mem_Gs_iff] using hζ

/-! ### Deliverable 1: cut times -/

/-- Almost surely the cut times are strictly increasing (in particular all finite and `≥ m`). -/
theorem ae_qCutTime_strictMono (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, StrictMono (qCutTime ζ) := by
  filter_upwards [ae_infinite_Gs W hμ] with ζ hζ
  exact Regen.cutTime_strictMono hζ

/-- Almost surely `qCutTime ζ (m+1)` is a cut time: `1 ≤ n`, `A_n`, `B_n`. -/
theorem ae_qCutTime_mem (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m, 1 ≤ qCutTime ζ (m + 1) ∧ ζ ∈ quadA (qCutTime ζ (m + 1)) ∧
      ζ ∈ quadB (qCutTime ζ (m + 1)) := by
  filter_upwards [ae_infinite_Gs W hμ] with ζ hζ m
  exact (mem_Gs_iff _ _).1 (Regen.cutTime_mem hζ m)

/-- Almost surely every cut time is one of the `T_m`: `n` is a cut time iff `n = T_m`, some `m ≥ 1`. -/
theorem ae_qCutTime_range (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ n, (1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n) ↔ ∃ m, qCutTime ζ (m + 1) = n := by
  filter_upwards [ae_infinite_Gs W hμ] with ζ hζ n
  constructor
  · intro h
    have := Nat.subset_range_nth (p := fun n => ζ ∈ Gs Walk.Lstep Walk.Rstep n)
      ((mem_Gs_iff ζ n).2 h)
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    exact (mem_Gs_iff _ _).1 (Regen.cutTime_mem hζ m)

/-- The hitting time `τ_k^R = inf {n ≥ 1 : R̂(n) = -k}` of the quadrant walk (as a natural number;
`0` if the set is empty, which has probability zero by `ae_tauR_finite`). -/
def qTauR (ζ : ℕ → Step) (k : ℕ) : ℕ := sInf {n | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)}

/-- `m_k = max {m : T_m ≤ τ_k^R}`. -/
def qMk (ζ : ℕ → Step) (k : ℕ) : ℕ := sSup {m | qCutTime ζ m ≤ qTauR ζ k}

theorem neg_le_R (ζ : ℕ → Step) (n : ℕ) : -(n : ℤ) ≤ (ZwalkN ζ n).2 := by
  induction n with
  | zero => simp [ZwalkN_zero']
  | succ n ih => have := R_succ_ge ζ n; push_cast; omega

theorem le_qTauR {ζ : ℕ → Step} {k : ℕ} (h : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)) :
    k ≤ qTauR ζ k := by
  have hm := Nat.sInf_mem (s := {n | 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ)}) h
  have := neg_le_R ζ (qTauR ζ k)
  have h2 : (ZwalkN ζ (qTauR ζ k)).2 = -(k : ℤ) := hm.2
  omega

/-- **`m_k` is a.s. finite and `m_k → ∞`** (`bg25:eq4.8`): for `k ≥ 1`, the set `{m : T_m ≤ τ_k^R}`
is bounded, `T_{m_k} ≤ τ_k^R < T_{m_k + 1}`, and `m_k → ∞`. -/
theorem ae_qMk (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, (∀ k, 1 ≤ k → BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} ∧
        qCutTime ζ (qMk ζ k) ≤ qTauR ζ k ∧ qTauR ζ k < qCutTime ζ (qMk ζ k + 1)) ∧
      Filter.Tendsto (qMk ζ) Filter.atTop Filter.atTop := by
  filter_upwards [ae_qCutTime_strictMono W hμ, ae_tauR_finite W hμ] with ζ hmono hτ
  have hbdd : ∀ k, BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} := fun k =>
    ⟨qTauR ζ k, fun m hm => (hmono.id_le m).trans hm⟩
  have hne : ∀ k, {m | qCutTime ζ m ≤ qTauR ζ k}.Nonempty := fun k => ⟨0, by simp [qCutTime_zero]⟩
  refine ⟨fun k hk => ⟨hbdd k, ?_, ?_⟩, ?_⟩
  · exact Nat.sSup_mem (hne k) (hbdd k)
  · by_contra h
    have : qMk ζ k + 1 ≤ qMk ζ k :=
      le_csSup (hbdd k) (show qMk ζ k + 1 ∈ _ from not_lt.1 h)
    omega
  · refine Filter.tendsto_atTop_atTop.2 fun M => ?_
    refine ⟨max 1 (qCutTime ζ M), fun k hk => ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have h1 := le_qTauR (hτ k hk1)
    have : M ∈ {m | qCutTime ζ m ≤ qTauR ζ k} :=
      le_trans (le_trans (le_max_right _ _) hk) h1
    exact le_csSup (hbdd k) this

/-! ### Deliverable 2: characterisation of `{T_m = n}` -/

open Finset in
/-- `E_{m,n}`: `A_n` holds and exactly `m` indices `j ∈ [1, n)` satisfy `A_j` and
`L̂(j) ≤ L̂(i)` for `j ≤ i ≤ n`.  An event of the first `n` coordinates (`depsBelow_quadE`). -/
def quadE (m n : ℕ) : Set (ℕ → Step) :=
  {ζ | ζ ∈ quadA n ∧ #{j ∈ Finset.range n | 1 ≤ j ∧ ζ ∈ quadA j ∧
    ∀ i, j ≤ i → i ≤ n → (ZwalkN ζ j).1 ≤ (ZwalkN ζ i).1} = m}

theorem quadE_eq (m n : ℕ) : quadE m n = Regen.Etr Walk.Lstep Walk.Rstep m n := by
  ext ζ
  simp only [quadE, Regen.Etr, Set.mem_ofPred_eq, Walk.Aset_Rstep_eq, Walk.Lsum_Lstep]

theorem depsBelow_quadE (m n : ℕ) : DepsBelow n (quadE m n) := by
  rw [quadE_eq]; exact Regen.depsBelow_Etr m n

/-- **Characterisation of `{T_m = n}` (S37.2 `#char`).** For `n ≥ 1`,
`{T_{m+1} = n} = E_{m,n} ∩ B_n`. -/
theorem qCutTime_succ_eq_inter (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {ζ | qCutTime ζ (m + 1) = n} = quadE m n ∩ quadB n := by
  have := Regen.cutTime_succ_eq_Etr_inter (lstep := Walk.Lstep) (rstep := Walk.Rstep) m hn
  rw [quadE_eq, ← Walk.Bset_Lstep_eq]
  exact this

theorem measurableSet_qCutTime_eq (m n : ℕ) : MeasurableSet {ζ | qCutTime ζ m = n} :=
  Regen.measurableSet_cutTime_eq (lstep := Walk.Lstep) (rstep := Walk.Rstep) m n

/-! ### Deliverable 3: regeneration -/

/-- **Regeneration at `B_n` for a cylinder.** -/
theorem quad_regen_cyl (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (w : List Step) {A : Set (ℕ → Step)} (hA : MeasurableSet A) :
    μ (fixedCyl w ∩ quadB w.length ∩ shiftN w.length ⁻¹' A) =
      μ (fixedCyl w ∩ quadB w.length) * μ A := by
  rw [quadrantLaw_eq_Phat W hμ, ← Walk.Bset_Lstep_eq]
  exact Regen.Phat_cyl_inter_Bset_inter_shift w hA

/-- **Regeneration at `T_{m+1} = n`** for any past event `C` of the first `n` coordinates. -/
theorem quad_regen_cutTime (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {C : Set (ℕ → Step)} (hC : DepsBelow n C)
    {A : Set (ℕ → Step)} (hA : MeasurableSet A) :
    μ ({ζ | qCutTime ζ (m + 1) = n} ∩ C ∩ shiftN n ⁻¹' A) =
      μ ({ζ | qCutTime ζ (m + 1) = n} ∩ C) * μ A := by
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.Phat_cutTime_inter_shift m hn hC hA

/-- **Regeneration at `T_{m+1} = n`** with a fixed past word `w` of length `n`. -/
theorem quad_regen_cutTime_cyl (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) (m : ℕ) (w : List Step) (hw : 1 ≤ w.length)
    {A : Set (ℕ → Step)} (hA : MeasurableSet A) :
    μ ({ζ | qCutTime ζ (m + 1) = w.length} ∩ fixedCyl w ∩ shiftN w.length ⁻¹' A) =
      μ ({ζ | qCutTime ζ (m + 1) = w.length} ∩ fixedCyl w) * μ A := by
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.Phat_cutTime_inter_cyl_shift m w hw hA

/-! ### Deliverable 4: i.i.d. segments -/

/-- The `j`-th segment `Z_j = ζ|[T_{j-1}, T_j)` (a finite word; `j ≥ 1`). -/
abbrev qZ (ζ : ℕ → Step) (j : ℕ) : List Step := Regen.Zseg Walk.Lstep Walk.Rstep ζ j

theorem measurableSet_qZ_eq (j : ℕ) (w : List Step) : MeasurableSet {ζ | qZ ζ j = w} :=
  Regen.measurableSet_Zseg_eq j w

/-- **Shift form** (`bg25:eq4.11`): `μ(Z_1 = w ∩ θ_{|w|}⁻¹ A) = μ(Z_1 = w) μ(A)` for `w ≠ []`. -/
theorem quad_Z1_inter_shift (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (w : List Step) (hw : w ≠ []) {A : Set (ℕ → Step)} (hA : MeasurableSet A) :
    μ ({ζ | qZ ζ 1 = w} ∩ shiftN w.length ⁻¹' A) = μ {ζ | qZ ζ 1 = w} * μ A := by
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.measure_Zseg_one_inter_shift w hw hA

/-- **I.i.d. segments, word form** (`bg25:eq4.11`): for all `k` and words `w_1, …, w_k`,
`μ(Z_1 = w_1, …, Z_k = w_k) = ∏_j μ(Z_1 = w_j)`. -/
theorem quad_iid_words (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (k : ℕ) (w : ℕ → List Step) :
    μ {ζ | ∀ i < k, qZ ζ (i + 1) = w i} = ∏ i ∈ Finset.range k, μ {ζ | qZ ζ 1 = w i} := by
  have hae : ∀ᵐ ζ ∂(Phat W.nu Walk.Lstep 0), {n | ζ ∈ Gs Walk.Lstep Walk.Rstep n}.Infinite := by
    rw [← quadrantLaw_eq_Phat W hμ]; exact ae_infinite_Gs W hμ
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.measure_Zseg_words hae k w

/-- **I.i.d. segments, set form**: `μ(Z_1 ∈ B_0, …, Z_k ∈ B_{k-1}) = ∏_i μ(Z_1 ∈ B_i)`. -/
theorem quad_iid_product (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (k : ℕ) (B : ℕ → Set (List Step)) :
    μ {ζ | ∀ i < k, qZ ζ (i + 1) ∈ B i} = ∏ i ∈ Finset.range k, μ {ζ | qZ ζ 1 ∈ B i} := by
  have hae : ∀ᵐ ζ ∂(Phat W.nu Walk.Lstep 0), {n | ζ ∈ Gs Walk.Lstep Walk.Rstep n}.Infinite := by
    rw [← quadrantLaw_eq_Phat W hμ]; exact ae_infinite_Gs W hμ
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.measure_Ev hae k B

/-- **Identical distribution**: `Z_{j+1} ∼ Z_1`. -/
theorem quad_Z_succ_mem (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (j : ℕ) (S : Set (List Step)) : μ {ζ | qZ ζ (j + 1) ∈ S} = μ {ζ | qZ ζ 1 ∈ S} := by
  have hae : ∀ᵐ ζ ∂(Phat W.nu Walk.Lstep 0), {n | ζ ∈ Gs Walk.Lstep Walk.Rstep n}.Infinite := by
    rw [← quadrantLaw_eq_Phat W hμ]; exact ae_infinite_Gs W hμ
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.measure_Zseg_succ_mem hae j S

/-- **The segments `Z_1, Z_2, …` are independent** (`iIndepFun`, with the discrete σ-algebra on
finite words). -/
theorem quad_iIndepFun (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    iIndepFun (m := fun _ => (⊤ : MeasurableSpace (List Step)))
      (fun (j : ℕ) (ζ : ℕ → Step) => qZ ζ (j + 1)) μ := by
  have hae : ∀ᵐ ζ ∂(Phat W.nu Walk.Lstep 0), {n | ζ ∈ Gs Walk.Lstep Walk.Rstep n}.Infinite := by
    rw [← quadrantLaw_eq_Phat W hμ]; exact ae_infinite_Gs W hμ
  rw [quadrantLaw_eq_Phat W hμ]
  exact Regen.iIndepFun_Zseg hae

end BipolarBusemann.Internal.Quadrant
