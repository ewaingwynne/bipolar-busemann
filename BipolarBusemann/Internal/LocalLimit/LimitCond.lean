/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.LimitFinite
public import BipolarBusemann.Internal.LocalLimit.WindowStep
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# The finite rooted law as a uniform-edge walk law (packet LL-B5, deliverable 2, part 3)

For `n = m + 1` and `ℓ, r ≥ 1`, with `E = coneEvent n ℓ r` and `P = W.lawZ`:

* `lawMnRooted_eq_cond`: `lawMnRooted n ℓ r T = n⁻¹ ∑_{j ≤ m} P[ locOf (shiftSeq ξ 0) m j ∈ T | E ]`
  for every measurable `T ⊆ LocalMap` (Theorem 2.5 and Corollary 2.6: the class of the cone walk has
  mass `P(cyl w) / P(E)`; the edges of `M_n` are `λ_0, …, λ_m`);
* `isProbabilityMeasure_lawMnRooted`: `lawMnRooted n ℓ r` is a probability measure as soon as
  `P(E) > 0`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball KState Cor26

theorem ofRoot_congr {s s' : KState} (hs : Good s) (hs' : Good s') {d d' : ℕ}
    (h : d < 2 * s.E.length) (h' : d' < 2 * s'.E.length) (hss : s = s') (hdd : d = d') :
    LocalMap.ofRooted (kRF s hs ⟨d, h⟩) = LocalMap.ofRooted (kRF s' hs' ⟨d', h'⟩) := by
  subst hss; subst hdd; rfl

theorem locOf_congr {ζ ζ' : ℕ → Step} (m j : ℕ) (hj : j ≤ m) (h : ∀ i < m, ζ i = ζ' i) :
    locOf ζ m j hj = locOf ζ' m j hj :=
  ofRoot_congr _ _ _ _ (stageN_congr m h) (by rw [lamId_congr hj h])

/-- The event that the point of `LocalMap` of the stage `m_{0,m}` rooted at `λ_j` lies in `T`. -/
def evT (T : Set LocalMap) (m j : ℕ) (hj : j ≤ m) : Set (ℤ → Step) :=
  {ξ | locOf (shiftSeq ξ 0) m j hj ∈ T}

theorem shiftSeq_eq_of_mem_cyl {m : ℕ} {w : List Step} (hw : w.length = m) {ξ : ℤ → Step}
    (hξ : ξ ∈ cyl w) : ∀ i < m, shiftSeq ξ 0 i = stepSeq w i := by
  intro i hi
  have h1 : walkPrefix ξ w.length = w := hξ
  have hi' : i < w.length := by omega
  rw [walkPrefix_eq_map] at h1
  have h2 := congrArg (fun l => l[i]?) h1
  simp only [List.getElem?_map, List.getElem?_range hi'] at h2
  simp only [shiftSeq, stepSeq, List.getD_eq_getElem?_getD, ← h2]
  simp [Internal.LocalLimit.twoToOne]

open scoped Classical in
theorem lawZ_inter_evT (W : Weights) {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (T : Set LocalMap)
    (j : ℕ) (hj : j ≤ m) :
    W.lawZ (coneEvent (m + 1) ℓ r ∩ evT T m j hj) =
      ∑' c : Mnlr (m + 1) ℓ r, T.indicator (1 : LocalMap → ℝ≥0∞)
        (locOf (stepSeq (coneList hℓ hr c)) m j hj) * (W.c ^ m * (weight W.ω c : ℝ≥0∞)) := by
  have hfin := finite_coneWalk (n := m + 1) (ℓ := ℓ) (r := r) hℓ hr
  have hcount : Countable (ConeWalk (m + 1) ℓ r) := Finite.to_countable
  have hset : coneEvent (m + 1) ℓ r ∩ evT T m j hj =
      ⋃ w : ConeWalk (m + 1) ℓ r,
        if locOf (stepSeq w.1) m j hj ∈ T then cyl w.1 else ∅ := by
    rw [coneEvent_eq_iUnion (by omega : 1 ≤ m + 1), Set.iUnion_inter]
    refine Set.iUnion_congr fun w => ?_
    have hl : w.1.length = m := by have := length_cone w; omega
    ext ξ
    by_cases hξ : ξ ∈ cyl w.1
    · have e : locOf (shiftSeq ξ 0) m j hj = locOf (stepSeq w.1) m j hj :=
        locOf_congr m j hj (shiftSeq_eq_of_mem_cyl hl hξ)
      by_cases ht : locOf (stepSeq w.1) m j hj ∈ T
      · simp [evT, e, ht, hξ]
      · simp [evT, e, ht]
    · by_cases ht : locOf (stepSeq w.1) m j hj ∈ T <;> simp [ht, hξ]
  rw [hset, measure_iUnion]
  · have : ∀ w : ConeWalk (m + 1) ℓ r,
        W.lawZ (if locOf (stepSeq w.1) m j hj ∈ T then cyl w.1 else ∅) =
          T.indicator (1 : LocalMap → ℝ≥0∞) (locOf (stepSeq w.1) m j hj) *
            (W.c ^ m * (weight W.ω (coneEquiv hℓ hr w) : ℝ≥0∞)) := fun w => by
      have := lawZ_cyl_cone W hℓ hr w
      simp only [Nat.add_sub_cancel] at this
      by_cases ht : locOf (stepSeq w.1) m j hj ∈ T <;> simp [ht, this]
    simp_rw [this]
    rw [← (coneEquiv hℓ hr).tsum_eq]
    refine tsum_congr fun w => ?_
    simp [coneList]
  · intro w w' hww
    simp only [Function.onFun]
    by_cases h1 : locOf (stepSeq w.1) m j hj ∈ T <;> by_cases h2 : locOf (stepSeq w'.1) m j hj ∈ T <;>
      simp only [h1, h2, if_true, if_false]
    · exact cyl_disjoint (fun h => hww (Subtype.ext h)) (by rw [length_cone, length_cone])
    all_goals simp
  · intro w
    by_cases h1 : locOf (stepSeq w.1) m j hj ∈ T <;> simp only [h1, if_true, if_false]
    · exact measurableSet_cyl _
    · exact MeasurableSet.empty

open scoped Classical in
/-- **The finite rooted law as a uniform-edge walk law** (Theorem 2.5 and Corollary 2.6). -/
theorem lawMnRooted_eq_cond (W : Weights) {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {T : Set LocalMap}
    (hT : MeasurableSet T) :
    W.lawMnRooted (m + 1) ℓ r T = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ j : Fin (m + 1), (W.lawZ[|coneEvent (m + 1) ℓ r]) (evT T m j (by omega)) := by
  have hfin := finite_coneWalk (n := m + 1) (ℓ := ℓ) (r := r) hℓ hr
  haveI : Fintype (Mnlr (m + 1) ℓ r) := Fintype.ofFinite _
  have hE : MeasurableSet (coneEvent (m + 1) ℓ r) :=
    WindowStep.measurableSet_coneEvent' _ _ _
  have hK0 : W.c ^ m ≠ 0 := pow_ne_zero _ (Walk.c_pos W).ne'
  have hKT : W.c ^ m ≠ ⊤ := ENNReal.pow_ne_top (Walk.c_ne_top W)
  have hZ : W.lawZ (coneEvent (m + 1) ℓ r) = W.c ^ m * W.massMn (m + 1) ℓ r := by
    have := lawZ_coneEvent_eq W (n := m + 1) (ℓ := ℓ) (r := r) (by omega) hℓ hr
    simpa using this
  rw [lawMnRooted_apply W hℓ hr hT]
  have hterm : ∀ j : Fin (m + 1), (W.lawZ[|coneEvent (m + 1) ℓ r]) (evT T m j (by omega)) =
      (W.massMn (m + 1) ℓ r)⁻¹ * ∑ c : Mnlr (m + 1) ℓ r, (weight W.ω c : ℝ≥0∞) *
        T.indicator (1 : LocalMap → ℝ≥0∞) (locOf (stepSeq (coneList hℓ hr c)) m j (by omega)) := by
    intro j
    rw [cond_apply hE, hZ, lawZ_inter_evT W hℓ hr T j (by omega), tsum_fintype,
      ENNReal.mul_inv (Or.inl hK0) (Or.inl hKT), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hKK : (W.c ^ m)⁻¹ * W.c ^ m = 1 := ENNReal.inv_mul_cancel hK0 hKT
    calc (W.c ^ m)⁻¹ * (W.massMn (m + 1) ℓ r)⁻¹ * (T.indicator (1 : LocalMap → ℝ≥0∞)
            (locOf (stepSeq (coneList hℓ hr c)) m j (by omega)) * (W.c ^ m * (weight W.ω c : ℝ≥0∞)))
        = ((W.c ^ m)⁻¹ * W.c ^ m) * ((W.massMn (m + 1) ℓ r)⁻¹ * ((weight W.ω c : ℝ≥0∞) *
            T.indicator (1 : LocalMap → ℝ≥0∞)
              (locOf (stepSeq (coneList hℓ hr c)) m j (by omega)))) := by ring
      _ = _ := by rw [hKK, one_mul]
  simp_rw [hterm]
  rw [tsum_fintype]
  simp only [edgeCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`lawMnRooted n ℓ r` is a probability measure** whenever `P[E(n, ℓ, r)] > 0`. -/
theorem isProbabilityMeasure_lawMnRooted (W : Weights) {n ℓ r : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hr : 1 ≤ r) (hP : W.lawZ (coneEvent n ℓ r) ≠ 0) :
    IsProbabilityMeasure (W.lawMnRooted n ℓ r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE : MeasurableSet (coneEvent (m + 1) ℓ r) :=
    WindowStep.measurableSet_coneEvent' _ _ _
  haveI : IsProbabilityMeasure (W.lawZ[|coneEvent (m + 1) ℓ r]) := cond_isProbabilityMeasure hP
  refine ⟨?_⟩
  rw [lawMnRooted_eq_cond W hℓ hr MeasurableSet.univ]
  have : ∀ j : Fin (m + 1), (W.lawZ[|coneEvent (m + 1) ℓ r]) (evT Set.univ m j (by omega)) = 1 := by
    intro j
    have : evT Set.univ m j (by omega) = Set.univ := by ext ξ; simp [evT]
    rw [this]; exact measure_univ
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

end Internal.LocalLimit.Limit

end BipolarBusemann

end
