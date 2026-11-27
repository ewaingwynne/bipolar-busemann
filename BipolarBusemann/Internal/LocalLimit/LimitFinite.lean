/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitIso
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Frozen.Local.Weights_lawMnRooted
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.instFiniteMnlr
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap

/-!
# The finite rooted law as a sum over cone walks (packet LL-B5, deliverable 2, part 2)

For `n = m + 1`, `ℓ, r ≥ 1`, and a measurable `T ⊆ LocalMap`,
`lawMnRooted n ℓ r T = C⁻¹ ∑_{classes c} ω(c) · n⁻¹ ∑_{j ≤ m} 1_T (locOf (stepSeq w_c) m j)`
where `w_c` is the cone walk of `c` (Theorem 2.5).  The fibre average over labelled representatives
cancels because `ofRooted` of the rooted systems is isomorphism invariant (`rfIso_of_diso`), and the
non-missing tail darts of a representative are the edges `λ_0, …, λ_m` (`tails_sum`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball KState Cor26

/-- The cone walk (as a list) of the class `c`. -/
def coneList {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (c : Mnlr n ℓ r) : List Step :=
  ((coneEquiv hℓ hr).symm c).1

theorem coneList_length {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (c : Mnlr n ℓ r) :
    (coneList hℓ hr c).length + 1 = n :=
  ((coneEquiv hℓ hr).symm c).2.1

/-- The finite sum of indicators of `T` along the edges `λ_0, …, λ_m` of the cone map of `c`. -/
def edgeCount {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (T : Set LocalMap) (c : Mnlr (m + 1) ℓ r) :
    ℝ≥0∞ :=
  ∑ j : Fin (m + 1), T.indicator (1 : LocalMap → ℝ≥0∞) (locOf (stepSeq (coneList hℓ hr c)) m j (by omega))

open Classical in
theorem fibre_sum {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (T : Set LocalMap) (c : Mnlr (m + 1) ℓ r)
    (M : Rep (m + 1) ℓ r) (hM : Quotient.mk (isoSetoid (m + 1) ℓ r) M = c) :
    ∑' d : {d : Fin (2 * (m + 1)) // M.1.tail d ∧ ¬ M.1.missing d},
        T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M.1 d.1)) = edgeCount hℓ hr T c := by
  have hl : (coneList hℓ hr c).length = m := by have := coneList_length hℓ hr c; omega
  obtain ⟨M0, hM0, ⟨K0⟩⟩ := kreps_coneEquiv hℓ hr ((coneEquiv hℓ hr).symm c)
  rw [Equiv.apply_symm_apply] at hM0
  have K : KIso (stageN (stepSeq (coneList hℓ hr c)) m) M0.1 := by
    have e := stageN_stepSeq (coneList hℓ hr c)
    rw [hl] at e
    rw [e]; exact K0
  obtain ⟨D⟩ : Nonempty (DIso M.1 M0.1) := Quotient.exact (hM.trans hM0.symm)
  let e1 : {d : Fin (2 * (m + 1)) // M.1.tail d ∧ ¬ M.1.missing d} ≃
      {d : Fin (2 * (m + 1)) // M0.1.tail d ∧ ¬ M0.1.missing d} :=
    D.e.subtypeEquiv fun d => by rw [D.tail d, D.missing d]
  have : ∀ d : {d : Fin (2 * (m + 1)) // M.1.tail d ∧ ¬ M.1.missing d},
      T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M0.1 (e1 d).1)) =
        T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M.1 d.1)) := fun d => by
    rw [ofRooted_eq_of_iso (rfIso_of_diso D d.1)]
    rfl
  calc _ = ∑' d, T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M0.1 (e1 d).1)) :=
        tsum_congr fun d => (this d).symm
    _ = ∑' d0 : {d : Fin (2 * (m + 1)) // M0.1.tail d ∧ ¬ M0.1.missing d},
          T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M0.1 d0.1)) :=
        Equiv.tsum_eq e1 (fun d0 => T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M0.1 d0.1)))
    _ = _ := tails_sum _ m K M0.2.1.noMissing (T.indicator (1 : LocalMap → ℝ≥0∞))

open Classical in
theorem fibre_avg {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (T : Set LocalMap) (c : Mnlr (m + 1) ℓ r) :
    ((Nat.card {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} : ℝ≥0∞)⁻¹ *
      ∑' M : {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c},
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' d : {d : Fin (2 * (m + 1)) // M.1.1.tail d ∧ ¬ M.1.1.missing d},
            T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M.1.1 d.1)))) =
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * edgeCount hℓ hr T c := by
  have hfin : Finite {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} := by
    have : Finite (Rep (m + 1) ℓ r) := Subtype.finite
    infer_instance
  have hne : Nonempty {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} := by
    obtain ⟨M, hM⟩ := Quotient.exists_rep c
    exact ⟨⟨M, hM⟩⟩
  have hc0 : (Nat.card {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} : ℝ≥0∞)
      ≠ 0 := by
    have := Nat.card_pos (α := {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c})
    exact_mod_cast this.ne'
  have hcT : (Nat.card {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} : ℝ≥0∞)
      ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ∑' M : {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c},
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' d : {d : Fin (2 * (m + 1)) // M.1.1.tail d ∧ ¬ M.1.1.missing d},
            T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M.1.1 d.1))) =
      (Nat.card {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c} : ℝ≥0∞) *
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * edgeCount hℓ hr T c) := by
    have : ∀ M : {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c},
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' d : {d : Fin (2 * (m + 1)) // M.1.1.tail d ∧ ¬ M.1.1.missing d},
            T.indicator (1 : LocalMap → ℝ≥0∞) (LocalMap.ofRooted (rfRootedAt M.1.1 d.1))) =
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * edgeCount hℓ hr T c := fun M => by
      rw [fibre_sum hℓ hr T c M.1 M.2]
    simp_rw [this]
    haveI := Fintype.ofFinite {M : Rep (m + 1) ℓ r // Quotient.mk (isoSetoid (m + 1) ℓ r) M = c}
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]

open Classical in
/-- **The finite rooted law as a sum over cone walks.** -/
theorem lawMnRooted_apply (W : Weights) {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {T : Set LocalMap}
    (hT : MeasurableSet T) :
    W.lawMnRooted (m + 1) ℓ r T = (W.massMn (m + 1) ℓ r)⁻¹ *
      ∑' c : Mnlr (m + 1) ℓ r,
        (weight W.ω c : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * edgeCount hℓ hr T c) := by
  unfold Weights.lawMnRooted
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hT, Measure.dirac_apply' _ hT]
  congr 1
  refine tsum_congr fun c => ?_
  congr 1
  exact fibre_avg hℓ hr T c

end Internal.LocalLimit.Limit

end BipolarBusemann

end
