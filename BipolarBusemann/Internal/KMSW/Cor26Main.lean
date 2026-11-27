module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Cyl
public import BipolarBusemann.Frozen.Maps.Weights_lawMn
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# Corollary 2.6 from the sealed Theorem 2.5 (packet K8, deliverables 3 and 4)

* `Cor26.lawZ_coneEvent_eq`: `P[E(n,ℓ,r)] = c^{n-1} C_{n,ℓ,r}`;
* `Cor26.inter_coneEvent_eq_cyl`: `E(n,ℓ,r) ∩ {KReps (runSteps (walkPrefix ξ (n-1))) c}` is the cylinder of
  the unique cone walk of `c`;
* `Cor26.lawMn_singleton`: `lawMn {c} = C⁻¹ · weight c`;
* `Cor26.cor26_main`: the statement of `cor_2_6`.
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Cor26

variable {n ℓ r : ℕ}

theorem lawZ_coneEvent_eq (W : Weights) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    W.lawZ (coneEvent n ℓ r) = W.c ^ (n - 1) * W.massMn n ℓ r := by
  have := finite_coneWalk (n := n) hℓ hr
  have : Countable (ConeWalk n ℓ r) := Finite.to_countable
  rw [coneEvent_eq_iUnion hn, measure_iUnion]
  · simp_rw [lawZ_cyl_cone W hℓ hr]
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (coneEquiv hℓ hr).tsum_eq (fun c => (weight W.ω c : ℝ≥0∞))
  · intro w w' hww
    exact cyl_disjoint (fun h => hww (Subtype.ext h)) (by rw [length_cone, length_cone])
  · exact fun w => measurableSet_cyl _

theorem inter_coneEvent_eq_cyl (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (c : Mnlr n ℓ r) :
    coneEvent n ℓ r ∩ {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
      cyl ((coneEquiv hℓ hr).symm c).1 := by
  ext ξ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [mem_coneEvent_iff hn]
  constructor
  · rintro ⟨h1, h2⟩
    have := (kreps_iff_coneEquiv hℓ hr ⟨_, h1⟩ c).mp h2
    have h3 := (Equiv.eq_symm_apply (coneEquiv hℓ hr)).mpr this
    have h4 : walkPrefix ξ (n - 1) = ((coneEquiv hℓ hr).symm c).1 := congrArg Subtype.val h3
    show walkPrefix ξ ((coneEquiv hℓ hr).symm c).1.length = _
    rw [length_cone]
    exact h4
  · intro h
    have h1 : walkPrefix ξ ((coneEquiv hℓ hr).symm c).1.length = ((coneEquiv hℓ hr).symm c).1 := h
    rw [length_cone] at h1
    refine ⟨?_, ?_⟩
    · rw [h1]; exact ((coneEquiv hℓ hr).symm c).2
    · rw [h1]
      have := kreps_coneEquiv hℓ hr ((coneEquiv hℓ hr).symm c)
      rwa [Equiv.apply_symm_apply] at this

theorem lawMn_singleton (W : Weights) (c : Mnlr n ℓ r) :
    W.lawMn n ℓ r {c} = (W.massMn n ℓ r)⁻¹ * (weight W.ω c : ℝ≥0∞) := by
  have hm : MeasurableSet ({c} : Set (Mnlr n ℓ r)) := MeasurableSpace.measurableSet_top
  unfold Weights.lawMn
  rw [Measure.smul_apply, Measure.sum_apply _ hm, smul_eq_mul]
  congr 1
  rw [tsum_eq_single c]
  · simp [Measure.dirac_apply' _ hm]
  · intro m hm'
    simp [Measure.dirac_apply' _ hm, Set.indicator, hm']

/-- **Corollary 2.6** (statement of the anchor). -/
theorem cor26_main (W : Weights) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : 0 < W.lawZ (coneEvent n ℓ r)) :
    (∀ c : Mnlr n ℓ r,
      ProbabilityTheory.cond W.lawZ (coneEvent n ℓ r) {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
        W.lawMn n ℓ r {c}) ∧
    0 < W.massMn n ℓ r ∧ W.massMn n ℓ r = W.lawZ (coneEvent n ℓ r) / W.c ^ (n - 1) := by
  have := finite_coneWalk (n := n) hℓ hr
  have hc0 : W.c ^ (n - 1) ≠ 0 := pow_ne_zero _ (BipolarBusemann.Internal.Walk.c_pos W).ne'
  have hcT : W.c ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top (BipolarBusemann.Internal.Walk.c_ne_top W)
  have hE := lawZ_coneEvent_eq W hn hℓ hr (ℓ := ℓ) (r := r)
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [cond_apply (measurableSet_coneEvent hn), inter_coneEvent_eq_cyl hn hℓ hr,
      lawZ_cyl_cone W hℓ hr, Equiv.apply_symm_apply, hE, lawMn_singleton,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT)]
    calc (W.c ^ (n - 1))⁻¹ * (W.massMn n ℓ r)⁻¹ * (W.c ^ (n - 1) * (weight W.ω c : ℝ≥0∞))
        = ((W.c ^ (n - 1))⁻¹ * W.c ^ (n - 1)) * ((W.massMn n ℓ r)⁻¹ * (weight W.ω c : ℝ≥0∞)) := by
          ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hcT, one_mul]
  · rw [pos_iff_ne_zero]
    intro h0
    rw [hE, h0, mul_zero] at hP
    exact lt_irrefl _ hP
  · rw [ENNReal.eq_div_iff hc0 hcT, hE]

end Cor26

end BipolarBusemann

end

end
