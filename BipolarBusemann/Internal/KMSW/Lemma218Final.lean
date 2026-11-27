module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Lemma218Main

/-!
# Lemma 2.18: the bounds `0 < P[E(r)] < 1`, the null complement, and the assembly (packet K8)

* `Lemma218.eventR_null`: `E(r)` is, up to the null event `{τ_r = ⊤}`, covered by the images of cone walks;
* `Lemma218.lawZ_eventR_pos`: `P[E(r)] ≥ c^r > 0` (the cylinder of `r` east steps lies in `E(r)`);
* `Lemma218.lawZ_eventR_lt_one`: a first step `(-x, y)` with `x ≥ 1`, of positive probability, leaves `E(r)`;
* `Lemma218.lemma218_main`: the statement of `lemma_2_18`.
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Lemma218

open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Cor26

theorem eventR_inter_compl_null (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    W.lawZ (eventR r ∩ {ξ | ¬ ∃ (ℓ n : ℕ) (c : Mnlr n ℓ r) (k : ℕ), tauR r ξ = (k : ℕ∞) ∧
      KReps (runSteps (walkPrefix ξ (k - 1))) c}) = 0 := by
  refine measure_mono_null (fun ξ hξ => ?_) (lawZ_tauR_top W r hr)
  obtain ⟨hE, hT⟩ := hξ
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨hk1, ℓ', hℓ', hc, -⟩ := cone_of_tauR r hr hE hk.symm
  obtain ⟨c, hc'⟩ := Thm25.exists_kreps_cone hℓ' hr (⟨_, hc⟩ : ConeWalk k ℓ' r)
  exact hT ⟨ℓ', k, c, k, hk.symm, hc'⟩

theorem walkPrefix_replicate_east (r : ℕ) (hr : 1 ≤ r) (ξ : ℤ → Step)
    (h : ξ ∈ cyl (List.replicate r Step.east)) : ξ ∈ eventR r := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  rw [List.replicate_succ', mem_cyl_append] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : walkPrefix ξ j = List.replicate j Step.east := by simpa [cyl] using h1
  have h2' : ξ ((j + 1 : ℕ) : ℤ) = Step.east := by simpa using h2
  have hc : IsConeWalk (j + 1) (j + 1) (j + 1) (walkPrefix ξ (j + 1 - 1)) := by
    simp only [Nat.add_sub_cancel, h1']
    refine ⟨by simp, ?_, fun i hi => ?_⟩
    · simp [partSum, List.take_replicate, List.map_replicate, Step.vec]
    · simp only [List.length_replicate] at hi
      simp [partSum, List.take_replicate, List.map_replicate, Step.vec, Nat.min_eq_left hi]
      omega
  exact (tauR_of_cone (j + 1) (by omega) hc h2').2

theorem lawZ_eventR_pos (W : Weights) (r : ℕ) (hr : 1 ≤ r) : 0 < W.lawZ (eventR r) := by
  have h1 : W.lawZ (cyl (List.replicate r Step.east)) = W.c ^ r := by
    rw [lawZ_cyl]; simp [Weights.nuMass]
  have h2 : W.lawZ (cyl (List.replicate r Step.east)) ≤ W.lawZ (eventR r) :=
    measure_mono fun ξ hξ => walkPrefix_replicate_east r hr ξ hξ
  exact lt_of_lt_of_le (by rw [h1]; exact ENNReal.pow_pos (BipolarBusemann.Internal.Walk.c_pos W) _) h2

theorem exists_left_step (W : Weights) : ∃ p : ℕ+ × ℕ+, 2 ≤ (p.2 : ℕ) ∧ W.ω p.1 p.2 ≠ 0 := by
  by_contra hno0
  have hno : ∀ p : ℕ+ × ℕ+, 2 ≤ (p.2 : ℕ) → W.ω p.1 p.2 = 0 := fun p h =>
    by_contra fun hc => hno0 ⟨p, h, hc⟩
  have h0 : ∀ p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (W.ω p.1 p.2 : ℝ≥0∞) = 0 := by
    intro p
    by_cases h2 : 2 ≤ (p.2 : ℕ)
    · rw [hno p h2]; simp
    · have : (p.2 : ℕ) = 1 := by have := p.2.pos; omega
      simp [this]
  have := W.sum_right
  simp only [h0, tsum_zero] at this
  exact zero_ne_one this

theorem tauR_ge_one (r : ℕ) (ξ : ℤ → Step) : (1 : ℕ∞) ≤ tauR r ξ :=
  le_iInf₂ fun n hn => Nat.one_le_cast.mpr hn.1

theorem lawZ_eventR_lt_one (W : Weights) (r : ℕ) : W.lawZ (eventR r) < 1 := by
  have hP : IsProbabilityMeasure W.lawZ := by unfold Weights.lawZ; infer_instance
  obtain ⟨p, hp2, hp0⟩ := exists_left_step W
  let s : Step := BipolarBusemann.Internal.Walk.facePair p
  have hs : W.nuMass s = W.c * (W.ω p.1 p.2 : ℝ≥0∞) :=
    BipolarBusemann.Internal.Walk.nuMass_facePair W p
  have hpos : 0 < W.lawZ (cyl [s]) := by
    rw [lawZ_cyl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hs]
    exact ENNReal.mul_pos (BipolarBusemann.Internal.Walk.c_pos W).ne' (by simpa using hp0)
  have hsub : eventR r ⊆ (cyl [s])ᶜ := by
    intro ξ hE hcyl
    have h1 : ξ ((0 : ℕ) + 1 : ℤ) = s := by
      have : walkPrefix ξ 1 = [s] := hcyl
      rw [show (1 : ℕ) = 0 + 1 from rfl, walkPrefix_succ] at this
      simpa [walkPrefix_eq_map] using this
    have hL := hE 1 (by simpa using tauR_ge_one r ξ)
    have hz := Zwalk_succ ξ 0
    rw [Zwalk_zero, h1] at hz
    simp only [Nat.cast_one, zero_add] at hz hL
    rw [hz] at hL
    have hx : 1 ≤ (p.2.natPred : ℕ) := by
      have := PNat.natPred_add_one p.2; omega
    simp [s, BipolarBusemann.Internal.Walk.facePair, Step.vec] at hL
    omega
  calc W.lawZ (eventR r) ≤ W.lawZ (cyl [s])ᶜ := measure_mono hsub
    _ = 1 - W.lawZ (cyl [s]) := prob_compl_eq_one_sub (measurableSet_cyl _)
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'

/-- **Lemma 2.18** (statement of the anchor). -/
theorem lemma218_main (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    (0 < W.lawZ (eventR r) ∧ W.lawZ (eventR r) < 1) ∧
    (∀ (ℓ n : ℕ) (c : Mnlr n ℓ r),
      ProbabilityTheory.cond W.lawZ (eventR r)
        {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} =
        W.c ^ n * (weight W.ω c : ℝ≥0∞) / W.lawZ (eventR r)) ∧
    ProbabilityTheory.cond W.lawZ (eventR r)
      {ξ | ¬ ∃ (ℓ n : ℕ) (c : Mnlr n ℓ r) (k : ℕ), tauR r ξ = (k : ℕ∞) ∧
        KReps (runSteps (walkPrefix ξ (k - 1))) c} = 0 := by
  refine ⟨⟨lawZ_eventR_pos W r hr, lawZ_eventR_lt_one W r⟩, fun ℓ n c => ?_, ?_⟩
  · rw [cond_apply (measurableSet_eventR r), lawZ_eventR_inter W r hr c, div_eq_mul_inv, mul_comm]
  · rw [cond_apply (measurableSet_eventR r), eventR_inter_compl_null W r hr, mul_zero]

end Lemma218

end BipolarBusemann

end

end
