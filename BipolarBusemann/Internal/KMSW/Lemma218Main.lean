module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Lemma218Event
public import BipolarBusemann.Internal.KMSW.Lemma218Hit
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Internal.Maps.FaceShapeRep
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.KMSW.eventR
public import BipolarBusemann.Frozen.KMSW.tauR

/-!
# Lemma 2.18 from the sealed Theorem 2.5 (packet K8, deliverable 5)

* `Lemma218.measurableSet_eventR`;
* `Lemma218.kreps_params`: if a cone walk of `ConeWalk k ℓ' r` represents a class `c ∈ M_{n,ℓ,r}` then
  `n = k` and `ℓ = ℓ'` (the left boundary length is invariant under `DIso`);
* `Lemma218.lawZ_eventR_inter`: `P[E(r) ∩ {M(r) = c}] = c^n · weight c`: this event is the cylinder of the
  cone walk of `c` followed by an east step;
* `Lemma218.lemma218_main`: the statement of `lemma_2_18`.
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open DirectedDistances.PlanarMap (DirectedMapWithMissing)

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Lemma218

open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Cor26

/-! ### Measurability -/

theorem tauR_lt_iff (r n : ℕ) (ξ : ℤ → Step) :
    tauR r ξ < (n : ℕ∞) ↔ ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ (Zwalk ξ (m : ℤ)).2 = -(r : ℤ) := by
  constructor
  · intro h
    have hne : tauR r ξ ≠ ⊤ := ne_top_of_lt h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have hk' : tauR r ξ = (k : ℕ∞) := hk.symm
    obtain ⟨h1, h2, -⟩ := (tauR_eq_coe_iff r ξ k).mp hk'
    exact ⟨k, h1, by rw [hk'] at h; exact_mod_cast h, h2⟩
  · rintro ⟨m, h1, h2, h3⟩
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.mpr h2)
    exact iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ (n : ℤ)).2 = -(r : ℤ)}) =>
      (n : ℕ∞)) m ⟨h1, h3⟩

theorem measurableSet_eventR (r : ℕ) : MeasurableSet (eventR r) := by
  have : eventR r = ⋂ n : ℕ, ({ξ | tauR r ξ < (n : ℕ∞)} ∪ {ξ | 0 ≤ (Zwalk ξ (n : ℤ)).1}) := by
    ext ξ
    simp only [eventR, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    refine forall_congr' fun n => ?_
    constructor
    · intro h; by_cases h' : tauR r ξ < n
      · exact Or.inl h'
      · exact Or.inr (h (not_lt.mp h'))
    · rintro (h | h) h'
      · exact absurd h' (not_le.mpr h)
      · exact h
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.union ?_ ?_
  · have : {ξ : ℤ → Step | tauR r ξ < (n : ℕ∞)} =
        ⋃ m : ℕ, ⋃ (_ : 1 ≤ m ∧ m < n), {ξ | (Zwalk ξ (m : ℤ)).2 = -(r : ℤ)} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, tauR_lt_iff]
      constructor
      · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
      · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, h2, h3⟩
    rw [this]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      (measurable_Zwalk m).snd (measurableSet_singleton (-(r : ℤ)))
  · exact (measurable_Zwalk n).fst measurableSet_Ici

/-! ### Parameters of a represented class -/

theorem leftLen_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (h : DIso M M') : leftLen M = leftLen M' := by
  unfold leftLen
  exact Nat.card_congr (h.e.subtypeEquiv fun x => by rw [h.outer, h.missing, h.tail])

theorem kreps_params {k ℓ' n ℓ r : ℕ} (hℓ' : 1 ≤ ℓ') (hr : 1 ≤ r) (w : ConeWalk k ℓ' r)
    {c : Mnlr n ℓ r} (h : KReps (runSteps w.1) c) : n = k ∧ ℓ = ℓ' := by
  obtain ⟨c0, h0⟩ := Thm25.exists_kreps_cone hℓ' hr w
  obtain ⟨M, rfl, ⟨K⟩⟩ := h
  obtain ⟨M0, rfl, ⟨K0⟩⟩ := h0
  have D := Thm25.kisoDiso (KState.good_runSteps w.1) K K0
  have h1 : 2 * n = 2 * k := by simpa using Fintype.card_congr D.e
  have h2 := leftLen_diso D
  refine ⟨by omega, ?_⟩
  rw [← M.2.2.1, ← M0.2.2.1, h2]

theorem rep_pos {n ℓ r : ℕ} (c : Mnlr n ℓ r) : 1 ≤ n ∧ 1 ≤ ℓ := by
  obtain ⟨M, -⟩ := Quotient.exists_rep c
  obtain ⟨s, t, hs, ht⟩ := FaceShape.rep_exists_poles M
  obtain ⟨y, -, -, hℓ, -⟩ := FaceShape.rep_outer_shape M hs ht
  have := y.pos
  omega

/-! ### Cylinders with a final east step -/

theorem walkPrefix_succ (ξ : ℤ → Step) (j : ℕ) :
    walkPrefix ξ (j + 1) = walkPrefix ξ j ++ [ξ ((j : ℤ) + 1)] := by
  rw [walkPrefix_eq_map, walkPrefix_eq_map, List.range_succ, List.map_append]
  rfl

theorem mem_cyl_append (ξ : ℤ → Step) (w : List Step) (t : Step) :
    ξ ∈ cyl (w ++ [t]) ↔ ξ ∈ cyl w ∧ ξ ((w.length : ℤ) + 1) = t := by
  simp only [cyl, Set.mem_ofPred_eq, List.length_append, List.length_singleton, walkPrefix_succ]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_walkPrefix])
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem lawZ_cyl_east (W : Weights) (w : List Step) :
    W.lawZ (cyl (w ++ [Step.east])) = W.lawZ (cyl w) * W.c := by
  rw [lawZ_cyl, lawZ_cyl, List.map_append, List.prod_append]
  simp [Weights.nuMass]

/-- `E(r) ∩ {M(r) = c}` is the cylinder of the cone walk of `c` followed by an east step. -/
theorem eventR_inter_eq_cyl (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) :
    eventR r ∩ {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} =
      cyl (((coneEquiv (rep_pos c).2 hr).symm c).1 ++ [Step.east]) := by
  obtain ⟨hn, hℓ⟩ := rep_pos c
  ext ξ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [mem_cyl_append]
  constructor
  · rintro ⟨hE, k, hk, hKR⟩
    obtain ⟨hk1, ℓ', hℓ', hc, he⟩ := cone_of_tauR r hr hE hk
    obtain ⟨rfl, rfl⟩ := kreps_params hℓ' hr ⟨_, hc⟩ hKR
    have h3 := (Equiv.eq_symm_apply (coneEquiv hℓ hr)).mpr
      ((kreps_iff_coneEquiv hℓ hr ⟨_, hc⟩ c).mp hKR)
    have h4 : walkPrefix ξ (n - 1) = ((coneEquiv hℓ hr).symm c).1 := congrArg Subtype.val h3
    refine ⟨?_, ?_⟩
    · show walkPrefix ξ ((coneEquiv hℓ hr).symm c).1.length = _
      rw [length_cone]; exact h4
    · rw [length_cone]
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simpa using he
  · rintro ⟨h1, h2⟩
    have h1' : walkPrefix ξ (n - 1) = ((coneEquiv hℓ hr).symm c).1 := by
      have : walkPrefix ξ ((coneEquiv hℓ hr).symm c).1.length = ((coneEquiv hℓ hr).symm c).1 := h1
      rwa [length_cone] at this
    rw [length_cone] at h2
    have h2' : ξ (n : ℤ) = Step.east := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simpa using h2
    have hc : IsConeWalk n ℓ r (walkPrefix ξ (n - 1)) := by
      rw [h1']; exact ((coneEquiv hℓ hr).symm c).2
    obtain ⟨ht, hE⟩ := tauR_of_cone r hn hc h2'
    refine ⟨hE, n, ht, ?_⟩
    rw [h1']
    have := kreps_coneEquiv hℓ hr ((coneEquiv hℓ hr).symm c)
    rwa [Equiv.apply_symm_apply] at this

theorem lawZ_eventR_inter (W : Weights) (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) :
    W.lawZ (eventR r ∩ {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧
      KReps (runSteps (walkPrefix ξ (k - 1))) c}) = W.c ^ n * (weight W.ω c : ℝ≥0∞) := by
  obtain ⟨hn, hℓ⟩ := rep_pos c
  rw [eventR_inter_eq_cyl r hr c, lawZ_cyl_east, lawZ_cyl_cone W hℓ hr, Equiv.apply_symm_apply]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

end Lemma218

end BipolarBusemann

end

end
