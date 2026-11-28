module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusLimMeas
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.xEast
public import BipolarBusemann.Frozen.Infinite.xWest
public import BipolarBusemann.Frozen.Infinite.westVtx
public import BipolarBusemann.Frozen.Infinite.WestOut
public import BipolarBusemann.Frozen.Infinite.EastOut
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Infinite.leftVtxHalf
public import BipolarBusemann.Frozen.Infinite.eastVtx

/-!
# QB2: measurability of the boundary vertices as functions of the walk (packet QB2)

The vertex ids `eastVtx`, `westVtx`, `xk`, `yVtx`, `zVtx` (all `Option ℕ`-valued) are measurable
functions of the walk in the sense of `QbMeasOpt`, and so are the `ℕ`-valued versions
`(xk ζ k).getD 0` etc.  The cut vertex ids `qbCutId ζ j = endId ζ (qCutTime ζ (j+1)) false` (equal to
`qbCutVtx ζ j` on `QbGood ζ`) are measurable too.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

local instance : Nonempty Step := ⟨Step.east⟩

theorem QbMeasOpt.measurable_getD {g : (ℕ → Step) → Option ℕ} (h : QbMeasOpt g) :
    Measurable fun ζ => (g ζ).getD 0 := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ζ => (g ζ).getD 0) ⁻¹' {n} =
      {ζ | g ζ = some n} ∪ ({ζ | g ζ = none} ∩ {_ζ | n = 0}) := by
    ext ζ
    cases hg : g ζ with
    | none => simp [hg, eq_comm]
    | some m => simp [hg]
  rw [this]
  exact (h n).union (h.none_set.inter (MeasurableSet.const _))

/-! ### Boundary vertices from entries -/

theorem qbMeasOpt_eastVtx (i : ℕ) : QbMeasOpt fun ζ => eastVtx ζ i := by
  cases i with
  | zero => exact qbMeasOpt_some (measurable_endId 0 false)
  | succ i => exact QbMeasOpt.bind (qbMeasOpt_lrEntry i) fun e => qbMeasOpt_edgeEnd e true

theorem qbMeasOpt_westVtx (i : ℕ) : QbMeasOpt fun ζ => westVtx ζ i := by
  cases i with
  | zero => exact qbMeasOpt_some (measurable_endId 0 false)
  | succ i => exact QbMeasOpt.bind (qbMeasOpt_llEntry i) fun e => qbMeasOpt_edgeEnd e false

/-- `leftVtxHalf ζ (v ζ) k` for a measurable starting vertex. -/
theorem qbMeasOpt_leftVtxHalf {v : (ℕ → Step) → ℕ} (hv : Measurable v) (k : ℕ) :
    QbMeasOpt fun ζ => leftVtxHalf ζ (v ζ) k := by
  induction k with
  | zero => exact qbMeasOpt_some hv
  | succ k ih =>
    exact QbMeasOpt.bind ih fun u =>
      QbMeasOpt.bind (qbMeasOpt_leftOutHalf u) fun e => qbMeasOpt_edgeEnd e true

theorem qbMeasOpt_yVtx (k : ℕ) : QbMeasOpt fun ζ => yVtx ζ k :=
  qbMeasOpt_leftVtxHalf (measurable_endId 0 false) k

/-! ### The `Nat.count`-indexed enumerations -/

theorem measurableSet_count_eq {P : (ℕ → Step) → ℕ → Prop} (hP : ∀ t, MeasurableSet {ζ | P ζ t})
    (t i : ℕ) : MeasurableSet {ζ | Nat.count (P ζ) t = i} := by
  induction t generalizing i with
  | zero => simp only [Nat.count_zero]; exact MeasurableSet.const _
  | succ t ih =>
    have : {ζ | Nat.count (P ζ) (t + 1) = i} =
        ({ζ | P ζ t} ∩ ⋃ j : ℕ, ({_ζ | i = j + 1} ∩ {ζ | Nat.count (P ζ) t = j})) ∪
          ({ζ | P ζ t}ᶜ ∩ {ζ | Nat.count (P ζ) t = i}) := by
      ext ζ
      simp only [Set.mem_ofPred_eq, Nat.count_succ, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_compl_iff]
      by_cases h : P ζ t
      · simp only [h, if_true, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · intro e; exact ⟨_, e.symm, rfl⟩
        · rintro ⟨j, hj, hc⟩; omega
      · simp [h]
    rw [this]
    exact ((hP t).inter (MeasurableSet.iUnion fun j =>
      (MeasurableSet.const _).inter (ih j))).union ((hP t).compl.inter (ih i))

/-- The vertex of the `i`-th `P`-index, in measurable form. -/
theorem qbMeasOpt_countSel {P : (ℕ → Step) → ℕ → Prop} (hP : ∀ t, MeasurableSet {ζ | P ζ t})
    {vtx : (ℕ → Step) → ℕ → Option ℕ} (hv : ∀ t, QbMeasOpt fun ζ => vtx ζ t) (i : ℕ) :
    QbMeasOpt fun ζ =>
      if h : ∃ t, P ζ t ∧ Nat.count (P ζ) t = i then vtx ζ h.choose else none := by
  intro c
  have : {ζ | (if h : ∃ t, P ζ t ∧ Nat.count (P ζ) t = i then vtx ζ h.choose else none) =
      some c} = ⋃ t : ℕ, ({ζ | P ζ t} ∩ {ζ | Nat.count (P ζ) t = i}) ∩ {ζ | vtx ζ t = some c} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    by_cases h : ∃ t, P ζ t ∧ Nat.count (P ζ) t = i
    · rw [dif_pos h]
      constructor
      · intro hc; exact ⟨h.choose, h.choose_spec, hc⟩
      · rintro ⟨t, ht, hc⟩
        have : t = h.choose := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := Nat.count_strict_mono ht.1 hlt
            rw [ht.2, h.choose_spec.2] at this; exact lt_irrefl _ this
          · have := Nat.count_strict_mono h.choose_spec.1 hlt
            rw [ht.2, h.choose_spec.2] at this; exact lt_irrefl _ this
        rw [← this]; exact hc
    · rw [dif_neg h]
      simp only [reduceCtorEq, false_iff, not_exists]
      rintro t ⟨⟨ht, hc⟩, -⟩
      exact h ⟨t, ht, hc⟩
  rw [this]
  exact MeasurableSet.iUnion fun t => ((hP t).inter (measurableSet_count_eq hP t i)).inter (hv t c)

theorem measurableSet_westOut (t : ℕ) : MeasurableSet {ζ | WestOut ζ t} := by
  have : {ζ | WestOut ζ t} = ⋃ v : ℕ, {ζ | westVtx ζ t = some v} ∩ {ζ | HasOut ζ v} := by
    ext ζ; simp [WestOut]
  rw [this]
  exact MeasurableSet.iUnion fun v => (qbMeasOpt_westVtx t v).inter (measurableSet_hasOut v)

theorem measurableSet_eastOut (t : ℕ) : MeasurableSet {ζ | EastOut ζ t} := by
  have : {ζ | EastOut ζ t} = {_ζ | 1 ≤ t} ∩
      ⋃ v : ℕ, {ζ | eastVtx ζ t = some v} ∩ {ζ | HasOut ζ v} := by
    ext ζ; simp [EastOut]
  rw [this]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun v => (qbMeasOpt_eastVtx t v).inter (measurableSet_hasOut v))

theorem qbMeasOpt_xWest (i : ℕ) : QbMeasOpt fun ζ => xWest ζ i :=
  qbMeasOpt_countSel (P := WestOut) measurableSet_westOut qbMeasOpt_westVtx i

theorem qbMeasOpt_xEast (i : ℕ) : QbMeasOpt fun ζ => xEast ζ i :=
  qbMeasOpt_countSel (P := EastOut) measurableSet_eastOut qbMeasOpt_eastVtx i

theorem qbMeasOpt_xk (k : ℤ) : QbMeasOpt fun ζ => xk ζ k := by
  unfold xk
  by_cases h : 0 < k
  · simp only [h, if_true]; exact qbMeasOpt_xEast _
  · simp only [h, if_false]; exact qbMeasOpt_xWest _

theorem qbMeasOpt_zVtx (k : ℕ) : QbMeasOpt fun ζ => zVtx ζ k :=
  QbMeasOpt.bind (qbMeasOpt_xWest 1) fun v =>
    qbMeasOpt_leftVtxHalf (v := fun _ => v) measurable_const k

/-! ### The `ℕ`-valued vertex ids -/

theorem measurable_xkId (k : ℤ) : Measurable fun ζ => (xk ζ k).getD 0 :=
  (qbMeasOpt_xk k).measurable_getD

theorem measurable_yVtxId (k : ℕ) : Measurable fun ζ => (yVtx ζ k).getD 0 :=
  (qbMeasOpt_yVtx k).measurable_getD

theorem measurable_zVtxId (k : ℕ) : Measurable fun ζ => (zVtx ζ k).getD 0 :=
  (qbMeasOpt_zVtx k).measurable_getD

/-! ### Cut vertex ids -/

/-- The id of the `j`-th cut vertex `λ̂_{T_{j+1}}^-`, as a function of the walk everywhere. -/
def qbCutId (ζ : ℕ → Step) (j : ℕ) : ℕ := endId ζ (qCutTime ζ (j + 1)) false

theorem qbMeasurable_qCutTime (m : ℕ) : Measurable fun ζ => qCutTime ζ m :=
  measurable_to_countable' fun n =>
    BipolarBusemann.Internal.Quadrant.Regen.measurableSet_cutTime_eq (lstep := Internal.Walk.Lstep)
      (rstep := Internal.Walk.Rstep) m n

theorem measurable_qbCutId (j : ℕ) : Measurable fun ζ => qbCutId ζ j := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ζ => qbCutId ζ j) ⁻¹' {n} =
      ⋃ t : ℕ, {ζ | qCutTime ζ (j + 1) = t} ∩ {ζ | endId ζ t false = n} := by
    ext ζ; simp [qbCutId]
  rw [this]
  exact MeasurableSet.iUnion fun t => (qbMeasurable_qCutTime (j + 1) (measurableSet_singleton t)).inter
    (measurable_endId t false (measurableSet_singleton n))

theorem qbCutVtx_eq_qbCutId {ζ : ℕ → Step} (hg : QbGood ζ) (j : ℕ) :
    qbCutVtx ζ j = hpOf ζ (qbCutId ζ j) := qbCutVtx_eq hg j

end BipolarBusemann.Internal.Section4

end
