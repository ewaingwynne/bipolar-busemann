module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Weight
public import BipolarBusemann.Internal.KMSW.Thm25Main
public import BipolarBusemann.Internal.LocalLimit.AssemblyTransfer
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Infrastructure.Walk.FixedPath
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Walk.partSum
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Maps.instFiniteMnlr
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# Cylinders of the two-sided walk and the cone event (packet K8, deliverable 3)

* `Cor26.cyl w`: the cylinder `{ξ | walkPrefix ξ |w| = w}`; `lawZ_cyl : lawZ (cyl w) = ∏ ν{w_j}`;
* `Cor26.coneEquiv`: the bijection of Theorem 2.5 between `ConeWalk n ℓ r` and `Mnlr n ℓ r`
  (hence `ConeWalk n ℓ r` is finite);
* `Cor26.mem_coneEvent_iff`: `ξ ∈ coneEvent n ℓ r ↔ IsConeWalk n ℓ r (walkPrefix ξ (n - 1))`;
* `Cor26.coneEvent_eq_iUnion`: the cone event is the disjoint union of the cylinders of the cone walks;
* `Cor26.lawZ_cyl_cone`: `lawZ (cyl w) = c^{n-1} · weight (class of w)`.
-/

open scoped ENNReal NNReal
open MeasureTheory

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Cor26

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.LocalLimit

/-- The cylinder of the walks starting with the list `w`. -/
def cyl (w : List Step) : Set (ℤ → Step) := {ξ | walkPrefix ξ w.length = w}

theorem walkPrefix_eq_map (ξ : ℤ → Step) (k : ℕ) :
    walkPrefix ξ k = (List.range k).map (twoToOne ξ) := by
  have h : ∀ l : List ℕ, l.flatMap (fun a : ℕ => [(a : ℤ)]) = l.map (fun a : ℕ => (a : ℤ)) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [walkPrefix, List.bind_eq_flatMap, List.pure_def, h, List.map_map]
  rfl

theorem cyl_eq_preimage (w : List Step) : cyl w = twoToOne ⁻¹' fixedCyl w := by
  ext ξ
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_preimage, mem_fixedCyl_iff, walkPrefix_eq_map]
  constructor
  · intro h i hi
    have := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_map, hi] using this
  · intro h
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simpa using h i (by simpa using h2)

theorem measurableSet_cyl (w : List Step) : MeasurableSet (cyl w) := by
  rw [cyl_eq_preimage]
  exact measurable_twoToOne (measurableSet_fixedCyl w)

theorem lawZ_cyl (W : Weights) (w : List Step) : W.lawZ (cyl w) = (w.map W.nuMass).prod := by
  rw [cyl_eq_preimage, (measurePreserving_twoToOne W).measure_preimage
    (measurableSet_fixedCyl w).nullMeasurableSet]
  unfold Weights.lawN
  rw [infinitePi_fixedCyl]
  simp only [BipolarBusemann.Internal.Walk.nu_singleton]

theorem cyl_disjoint {w w' : List Step} (h : w ≠ w') (hl : w.length = w'.length) :
    Disjoint (cyl w) (cyl w') := by
  rw [Set.disjoint_left]
  intro ξ h1 h2
  apply h
  have a : walkPrefix ξ w.length = w := h1
  have b : walkPrefix ξ w'.length = w' := h2
  rw [hl] at a
  exact a.symm.trans b

/-! ### The bijection of Theorem 2.5 -/

variable {n ℓ r : ℕ}

/-- The class represented by a cone walk, and the cone walk of a class (Theorem 2.5). -/
noncomputable def coneEquiv (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) : ConeWalk n ℓ r ≃ Mnlr n ℓ r :=
  Equiv.ofBijective (fun w => (Thm25.thm25_main hℓ hr).1 w |>.exists.choose)
    ⟨fun w w' h => by
      have h1 := ((Thm25.thm25_main hℓ hr).1 w).exists.choose_spec
      have h2 := ((Thm25.thm25_main hℓ hr).1 w').exists.choose_spec
      simp only at h
      rw [h] at h1
      exact Thm25.inj_cone hℓ hr h1 h2,
     fun c => by
      obtain ⟨w, hw, -⟩ := (Thm25.thm25_main hℓ hr).2 c
      refine ⟨w, ?_⟩
      exact ((Thm25.thm25_main hℓ hr).1 w).unique
        ((Thm25.thm25_main hℓ hr).1 w).exists.choose_spec hw⟩

theorem kreps_coneEquiv (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (w : ConeWalk n ℓ r) :
    KReps (runSteps w.1) (coneEquiv hℓ hr w) :=
  ((Thm25.thm25_main hℓ hr).1 w).exists.choose_spec

theorem kreps_iff_coneEquiv (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (w : ConeWalk n ℓ r) (c : Mnlr n ℓ r) :
    KReps (runSteps w.1) c ↔ coneEquiv hℓ hr w = c := by
  constructor
  · intro h
    exact (((Thm25.thm25_main hℓ hr).1 w).unique (kreps_coneEquiv hℓ hr w) h)
  · rintro rfl; exact kreps_coneEquiv hℓ hr w

theorem finite_coneWalk (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) : Finite (ConeWalk n ℓ r) :=
  Finite.of_injective _ (coneEquiv hℓ hr).injective

/-! ### The cone event as a union of cylinders -/

theorem sum_range_eq_list {α : Type*} [AddCommMonoid α] (g : ℕ → α) (j : ℕ) :
    ∑ i ∈ Finset.range j, g i = ((List.range j).map g).sum := by
  rw [Finset.sum_eq_multiset_sum]
  rfl

theorem Zwalk_eq_partSum (ξ : ℤ → Step) (k j : ℕ) (hj : j ≤ k) :
    Zwalk ξ (j : ℤ) = partSum (walkPrefix ξ k) j := by
  rw [Zwalk_twoToOne]
  unfold ZwalkN partSum
  rw [walkPrefix_eq_map, ← List.map_take, List.take_range, Nat.min_eq_left hj, List.map_map,
    sum_range_eq_list]
  rfl

theorem length_walkPrefix (ξ : ℤ → Step) (k : ℕ) : (walkPrefix ξ k).length = k := by
  rw [walkPrefix_eq_map]; simp

theorem mem_coneEvent_iff (hn : 1 ≤ n) (ξ : ℤ → Step) :
    ξ ∈ coneEvent n ℓ r ↔ IsConeWalk n ℓ r (walkPrefix ξ (n - 1)) := by
  have hl := length_walkPrefix ξ (n - 1)
  have hn' : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · rw [hl, ← Zwalk_eq_partSum ξ (n - 1) (n - 1) le_rfl, ← hn']; exact h1
    · have := h2 (j : ℤ) (Int.natCast_nonneg _) (by omega)
      rw [Zwalk_eq_partSum ξ (n - 1) j (by omega)] at this
      exact this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨hn, ?_, fun j hj0 hj1 => ?_⟩
    · rw [hn', Zwalk_eq_partSum ξ (n - 1) (n - 1) le_rfl]; rw [hl] at h1; exact h1
    · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
      rw [Zwalk_eq_partSum ξ (n - 1) j' (by omega)]
      exact h2 j' (by omega)

theorem coneEvent_eq_iUnion (hn : 1 ≤ n) :
    coneEvent n ℓ r = ⋃ w : ConeWalk n ℓ r, cyl w.1 := by
  ext ξ
  simp only [Set.mem_iUnion]
  rw [mem_coneEvent_iff hn]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, by
      show walkPrefix ξ (walkPrefix ξ (n - 1)).length = walkPrefix ξ (n - 1)
      rw [length_walkPrefix]⟩
  · rintro ⟨w, hw⟩
    have h1 : walkPrefix ξ w.1.length = w.1 := hw
    have h2 : w.1.length = n - 1 := by have := w.2.1; omega
    rw [h2] at h1
    rw [h1]
    exact w.2

theorem measurableSet_coneEvent [Finite (ConeWalk n ℓ r)] (hn : 1 ≤ n) :
    MeasurableSet (coneEvent n ℓ r) := by
  rw [coneEvent_eq_iUnion hn]
  exact MeasurableSet.iUnion fun w => measurableSet_cyl _

theorem length_cone (w : ConeWalk n ℓ r) : w.1.length = n - 1 := by
  have := w.2.1; omega

theorem coe_weightRep_eq (ω : ℕ+ → ℕ+ → ℝ≥0) (w : List Step) :
    (((facePairs w).map fun p => ω p.1 p.2).prod : ℝ≥0∞) =
      ((facePairs w).map fun p => (ω p.1 p.2 : ℝ≥0∞)).prod := by
  have := map_list_prod ENNReal.ofNNRealHom ((facePairs w).map fun p => ω p.1 p.2)
  rw [List.map_map] at this
  exact this

theorem lawZ_cyl_cone (W : Weights) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (w : ConeWalk n ℓ r) :
    W.lawZ (cyl w.1) = W.c ^ (n - 1) * (weight W.ω (coneEquiv hℓ hr w) : ℝ≥0∞) := by
  obtain ⟨M, hM, ⟨K⟩⟩ := kreps_coneEquiv hℓ hr w
  rw [← hM]
  have hw : weight W.ω (Quotient.mk (isoSetoid n ℓ r) M) = weightRep W.ω M := rfl
  rw [hw, weightRep_eq_of_kiso W.ω w.1 M K, coe_weightRep_eq, lawZ_cyl, prod_nuMass, length_cone]

end Cor26

end BipolarBusemann

end

end
