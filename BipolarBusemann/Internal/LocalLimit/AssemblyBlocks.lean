/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.PathsPhases5

/-!
# Lemma A.1, (M7): independence of the three blocks

On `W.lawN`, with `s = |phase12 q|`, `t = |phase45 q|`, the three events
phases 1-2 (a cylinder on `[0, s)`), the middle event (shifted by `s`, on `[s, s + i)`) and
phases 4-5 (a cylinder on `[s + i, s + i + t)`) are independent, and their intersection is contained
in `pathEvent (1, r) (s + i + t) (ℓ, 1)`:

`blocks_prob : q₀ ^ (m + q d) * P[pathEvent z i z] ≤ P[pathEvent (1,r) (m + q d + i) (ℓ,1)]`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

/-- The event `pathEvent x n y` depends only on the first `n` increments. -/
theorem depsBelow_pathEvent (x : ℤ × ℤ) (n : ℕ) (y : ℤ × ℤ) :
    DepsBelow n (pathEvent x n y) := by
  intro ω ω' h
  have hZ : ∀ j, j ≤ n → ZwalkN ω j = ZwalkN ω' j := fun j hj => by
    unfold ZwalkN
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (by simp at hi; omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hZ n le_rfl]; exact h1, fun j hj => by rw [← hZ j hj]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hZ n le_rfl]; exact h1, fun j hj => by rw [hZ j hj]; exact h2 j hj⟩

namespace PathNums

variable (P : PathNums)

/-- The intersection of the three blocks lies in the target event. -/
theorem blocks_subset (q i : ℕ) :
    fixedCyl (P.phase12 q) ∩ shiftN (P.phase12 q).length ⁻¹'
        (pathEvent (P.zpt q) i (P.zpt q) ∩ shiftN i ⁻¹' fixedCyl (P.phase45 q)) ⊆
      pathEvent P.start (P.m + q * P.d + i) P.target := by
  rintro ζ ⟨h1, h2, h3⟩
  set s := (P.phase12 q).length with hs
  set t := (P.phase45 q).length with ht
  set ζ' := shiftN s ζ with hζ'
  have hlen : P.m + q * P.d + i = s + i + t := by
    have := P.phase_length_total q; omega
  have hz : P.start + ZwalkN ζ s = P.zpt q := by
    rw [ZwalkN_eq_partSum h1 s le_rfl, partSum_length_eq_listSum]
    exact P.phase12_end q
  have hmid : P.start + ZwalkN ζ (s + i) = P.zpt q := by
    rw [ZwalkN_add, ← add_assoc, hz]; exact h2.1
  have hC : ∀ j, j ≤ t → P.start + ZwalkN ζ (s + i + j) = P.zpt q + partSum (P.phase45 q) j := by
    intro j hj
    rw [ZwalkN_add, ← add_assoc, hmid]
    have e : shiftN (s + i) ζ = shiftN i ζ' := by
      funext k; simp only [shiftN, hζ']; rw [add_assoc]
    rw [e, ZwalkN_eq_partSum h3 j hj]
  rw [hlen]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hC t le_rfl, partSum_length_eq_listSum]
    exact P.phase45_end q
  · by_cases hjs : j ≤ s
    · rw [ZwalkN_eq_partSum h1 j hjs]
      exact P.staysIn_phase12 q j hjs
    · by_cases hjm : j ≤ s + i
      · obtain ⟨j', rfl⟩ : ∃ j', j = s + j' := ⟨j - s, by omega⟩
        rw [ZwalkN_add, ← add_assoc, hz]
        exact h2.2 j' (by omega)
      · obtain ⟨j', rfl⟩ : ∃ j', j = s + i + j' := ⟨j - (s + i), by omega⟩
        rw [hC j' (by omega)]
        exact P.staysIn_phase45 q j' (by omega)

/-- **(M7), block independence.** -/
theorem blocks_prob (W : Weights) (q i : ℕ) :
    P.q0 W ^ (P.m + q * P.d) * W.lawN (pathEvent (P.zpt q) i (P.zpt q)) ≤
      W.lawN (pathEvent P.start (P.m + q * P.d + i) P.target) := by
  set s := (P.phase12 q).length with hs
  have hB : MeasurableSet (pathEvent (P.zpt q) i (P.zpt q) ∩ shiftN i ⁻¹' fixedCyl (P.phase45 q)) :=
    (measurableSet_pathEvent _ _ _).inter
      ((measurable_shiftN i) (measurableSet_fixedCyl _))
  have e1 := prob_inter_shiftN W.nu (depsBelow_fixedCyl (P.phase12 q) (le_refl s))
    (measurableSet_fixedCyl _) Step.east hB
  have e2 := prob_inter_shiftN W.nu (depsBelow_pathEvent (P.zpt q) i (P.zpt q))
    (measurableSet_pathEvent _ _ _) Step.east (measurableSet_fixedCyl (P.phase45 q))
  have f1 := pow_length_le_fixedCyl W.nu (P.q0 W) (P.phase12 q) fun x hx => by
    rw [Internal.Walk.nu_singleton]; exact (P.ABE_phase12 q).q0_le x hx
  have f2 := pow_length_le_fixedCyl W.nu (P.q0 W) (P.phase45 q) fun x hx => by
    rw [Internal.Walk.nu_singleton]; exact (P.ABE_phase45 q).q0_le x hx
  change W.lawN _ = W.lawN _ * W.lawN _ at e1 e2
  change _ ≤ W.lawN _ at f1 f2
  calc P.q0 W ^ (P.m + q * P.d) * W.lawN (pathEvent (P.zpt q) i (P.zpt q))
      = P.q0 W ^ (s + (P.phase45 q).length) * W.lawN (pathEvent (P.zpt q) i (P.zpt q)) := by
        rw [hs, P.phase_length_total]
    _ ≤ (W.lawN (fixedCyl (P.phase45 q)) * W.lawN (fixedCyl (P.phase12 q))) *
          W.lawN (pathEvent (P.zpt q) i (P.zpt q)) := by
        rw [pow_add, mul_comm (P.q0 W ^ s)]
        exact mul_le_mul_left (mul_le_mul' f2 f1) _
    _ = W.lawN (fixedCyl (P.phase12 q) ∩ shiftN s ⁻¹'
          (pathEvent (P.zpt q) i (P.zpt q) ∩ shiftN i ⁻¹' fixedCyl (P.phase45 q))) := by
        rw [e1, e2]; ring
    _ ≤ _ := measure_mono (P.blocks_subset q i)

end PathNums

end BipolarBusemann.Internal.LocalLimit

end

end
