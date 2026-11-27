/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.incr
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Internal.LocalLimit.PathsBasic

/-!
# From the two-sided walk law to the one-sided walk law

The map `twoToOne ξ = (i ↦ ξ (i + 1))` sends the two-sided increments of `W.lawZ` to the
one-sided increments of `W.lawN` (`measurePreserving_twoToOne`), it intertwines the walks
(`Zwalk_twoToOne`), and for `n ≥ 1`
`coneEvent n ℓ r = twoToOne ⁻¹' pathEvent (1, r) (n - 1) (ℓ, 1)` (`coneEvent_eq_preimage`).
Consequently `W.lawZ (coneEvent n ℓ r) = W.lawN (pathEvent (1, r) (n - 1) (ℓ, 1))`
(`lawZ_coneEvent`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

/-- The restriction of two-sided increments to the positive times, `ζ i = ξ (i + 1)`. -/
def twoToOne (ξ : ℤ → Step) : ℕ → Step := fun i => ξ ((i : ℤ) + 1)

theorem measurable_twoToOne : Measurable twoToOne :=
  Measurable.of_eval fun i => measurable_pi_apply ((i : ℤ) + 1)

/-- The restriction pushes `W.lawZ` forward to `W.lawN`. -/
theorem measurePreserving_twoToOne (W : Weights) :
    MeasurePreserving twoToOne W.lawZ W.lawN := by
  refine ⟨measurable_twoToOne, ?_⟩
  rw [Weights.lawN]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply measurable_twoToOne
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : twoToOne ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image (fun i : ℕ => (i : ℤ) + 1))) (fun j => t (j - 1).toNat) := by
    ext ξ
    simp only [twoToOne, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      have e : ((i : ℤ) + 1 - 1).toNat = i := by omega
      rw [e]; exact h i hi
    · intro h i hi
      have := h ((i : ℤ) + 1) ⟨i, hi, rfl⟩
      have e : ((i : ℤ) + 1 - 1).toNat = i := by omega
      rwa [e] at this
  rw [Weights.lawZ, this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : ((i : ℤ) + 1 - 1).toNat = i := by omega
    rw [e]
  · intro i _ j _ h; simpa using h

theorem Zwalk_twoToOne (ξ : ℤ → Step) (j : ℕ) : Zwalk ξ (j : ℤ) = ZwalkN (twoToOne ξ) j := by
  unfold Zwalk
  have h0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  simp only [h0, ↓reduceIte]
  clear h0
  induction j with
  | zero => simp [ZwalkN, incr]
  | succ j ih =>
    unfold ZwalkN at ih ⊢
    rw [Finset.sum_range_succ, ← ih]
    unfold incr
    have hI : Finset.Ioc 0 (((j + 1 : ℕ) : ℤ)) = insert ((j : ℤ) + 1) (Finset.Ioc 0 (j : ℤ)) := by
      ext x; simp; omega
    rw [hI, Finset.sum_insert (by simp)]
    simp [twoToOne, add_comm]

theorem coneEvent_eq_preimage (n ℓ r : ℕ) (hn : 1 ≤ n) :
    coneEvent n ℓ r = twoToOne ⁻¹' pathEvent (1, (r : ℤ)) (n - 1) ((ℓ : ℤ), 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  ext ξ
  simp only [coneEvent, Set.mem_ofPred_eq, Set.mem_preimage, pathEvent, Nat.add_sub_cancel]
  have hZ : ∀ j : ℕ, Zwalk ξ (j : ℤ) = ZwalkN (twoToOne ξ) j := Zwalk_twoToOne ξ
  have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [e, hZ]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [h1]; ext <;> simp
    · obtain ⟨a, b⟩ := h2 (j : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hj)
      rw [hZ] at a b
      simp only [mem_coneK, Prod.fst_add, Prod.snd_add]
      constructor <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_, fun j h0 hj => ?_⟩
    · have := Prod.ext_iff.1 h1
      simp only [Prod.fst_add, Prod.snd_add] at this
      ext <;> simp <;> omega
    · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
      have := h2 j' (by exact_mod_cast hj)
      rw [hZ]
      simp only [mem_coneK, Prod.fst_add, Prod.snd_add] at this
      constructor <;> omega

/-- **Two-sided to one-sided.** -/
theorem lawZ_coneEvent (W : Weights) (n ℓ r : ℕ) (hn : 1 ≤ n) :
    W.lawZ (coneEvent n ℓ r) = W.lawN (pathEvent (1, (r : ℤ)) (n - 1) ((ℓ : ℤ), 1)) := by
  rw [coneEvent_eq_preimage n ℓ r hn]
  exact (measurePreserving_twoToOne W).measure_preimage
    (measurableSet_pathEvent _ _ _).nullMeasurableSet

end BipolarBusemann.Internal.LocalLimit

end

end
