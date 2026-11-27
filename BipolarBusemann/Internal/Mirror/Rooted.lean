/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Mirror.Weighted
public import BipolarBusemann.Internal.Mirror.Local
public import BipolarBusemann.Frozen.Local.Weights_lawMnRooted
public import BipolarBusemann.Frozen.Local.rfRootedAt

/-!
# Mirror of the uniform-edge rooted laws (packet LL-C2)

Mirroring keeps `edgeInv`, `tail`, `missing` and the root and inverts `rot`, so
`rfRootedAt M.mirror d = (rfRootedAt M d).mirror`, and the tail darts of `M` and `M.mirror` coincide.

* `Mirror.rfRootedAt_mirror`;
* `Mirror.lawMnRooted_dual`: `(W.lawMnRooted n ℓ r).map LocalMap.mirror = W.dual.lawMnRooted n r ℓ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace Mirror

theorem rfRootedAt_mirror {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    rfRootedAt M.mirror d = (rfRootedAt M d).mirror := rfl

/-- The mirror as an equivalence of representatives. -/
def mirrorRepEquiv (n ℓ r : ℕ) : Rep n ℓ r ≃ Rep n r ℓ where
  toFun := mirrorRep
  invFun := mirrorRep
  left_inv := mirrorRep_mirrorRep
  right_inv := mirrorRep_mirrorRep

/-- The fibre of a class over `Rep`. -/
abbrev Fib (n ℓ r : ℕ) (c : Mnlr n ℓ r) : Type :=
  {M : Rep n ℓ r // Quotient.mk (isoSetoid n ℓ r) M = c}

/-- Mirror on fibres. -/
def fibEquiv (n ℓ r : ℕ) (c : Mnlr n ℓ r) : Fib n ℓ r c ≃ Fib n r ℓ (mirrorClass c) :=
  (mirrorRepEquiv n ℓ r).subtypeEquiv fun M => by
    change _ ↔ Quotient.mk (isoSetoid n r ℓ) (mirrorRep M) = mirrorClass c
    rw [← mirrorClass_mk]
    constructor
    · intro h; rw [h]
    · intro h
      exact (mirrorClass_mirrorClass (Quotient.mk (isoSetoid n ℓ r) M : Mnlr n ℓ r)).symm.trans
        ((congrArg mirrorClass h).trans (mirrorClass_mirrorClass c))

open Classical in
theorem lawMnRooted_apply (W : Weights) (n ℓ r : ℕ) (s : Set LocalMap) (hs : MeasurableSet s) :
    W.lawMnRooted n ℓ r s = (W.massMn n ℓ r)⁻¹ * ∑' c : Mnlr n ℓ r, (weight W.ω c : ℝ≥0∞) *
      ((Nat.card (Fib n ℓ r c) : ℝ≥0∞)⁻¹ * ∑' M : Fib n ℓ r c, (n : ℝ≥0∞)⁻¹ *
        ∑' d : {d : Fin (2 * n) // M.1.1.tail d ∧ ¬ M.1.1.missing d},
          s.indicator 1 (LocalMap.ofRooted (rfRootedAt M.1.1 d.1))) := by
  unfold Weights.lawMnRooted
  rw [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  congr 1
  refine tsum_congr fun c => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun M => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun d => ?_
  rw [Measure.dirac_apply' _ hs]

open Classical in
theorem lawMnRooted_dual (W : Weights) (n ℓ r : ℕ) :
    (W.lawMnRooted n ℓ r).map LocalMap.mirror = W.dual.lawMnRooted n r ℓ := by
  ext s hs
  rw [Measure.map_apply LocalMap.measurable_mirror hs,
    lawMnRooted_apply W n ℓ r _ (LocalMap.measurable_mirror hs), lawMnRooted_apply W.dual n r ℓ s hs,
    massMn_dual]
  congr 1
  rw [← (mirrorClassEquiv n ℓ r).tsum_eq]
  refine tsum_congr fun c => ?_
  change _ = (weight W.dual.ω (mirrorClass c) : ℝ≥0∞) * _
  rw [weight_mirrorClass]
  congr 1
  rw [Nat.card_congr (fibEquiv n ℓ r c)]
  congr 1
  refine Eq.trans (tsum_congr fun M => ?_) ((fibEquiv n ℓ r c).tsum_eq
    (fun M' : Fib n r ℓ (mirrorClass c) => (n : ℝ≥0∞)⁻¹ *
      ∑' d : {d : Fin (2 * n) // M'.1.1.tail d ∧ ¬ M'.1.1.missing d},
        s.indicator 1 (LocalMap.ofRooted (rfRootedAt M'.1.1 d.1))))
  congr 1
  refine tsum_congr fun d => ?_
  change (LocalMap.mirror ⁻¹' s).indicator 1 (LocalMap.ofRooted (rfRootedAt M.1.1 d.1)) =
    s.indicator 1 (LocalMap.ofRooted (rfRootedAt M.1.1.mirror d.1))
  rw [rfRootedAt_mirror, ← LocalMap.mirror_ofRooted]
  rfl

end Mirror

end BipolarBusemann

end

end
