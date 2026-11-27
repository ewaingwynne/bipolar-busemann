module

public import BipolarBusemann.Internal.CutGlue.SeparationSign
public import DirectedDistances.PlanarMap.PlanarFaceCycleSpace

/-!
# The planar side colouring of a source-sink path (packet CG2, part 4)

For a bipolar map `M` and a simple source-sink dart path `P` we construct
`side : Fin N → Bool` with

* `side = true` on `ulDarts ∪ P` and `side = false` on `lrDarts ∪ α P`;
* `side (φ d) = side d` for every internal dart `d` (`φ = faceSucc`);
* `side (α d) = side d` for every dart off the seam `P ∪ α P`.

The cycle `P + ulDarts` of the mod-two edge space is a sum of face boundaries
(`planar_cycle_eq_faceBoundary`, DLQG1, Apache-2.0); the sign on the path is the potential-flow
argument of `sign_of_edge_eq`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex EdgeSpace FaceSpace edgeClass faceClass vertexClass vertexBoundary faceBoundary
  planar_cycle_eq_faceBoundary faceBoundary_apply faceBoundary_one)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The mod-two edge indicator of `P + ulDarts`, on darts. -/
def pathCycle (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (d : Fin N) : ZMod 2 :=
  (if d ∈ P then 1 else 0) + (if M.edgeInv d ∈ P then 1 else 0) +
    (if d ∈ M.ulDarts then 1 else 0) + (if M.edgeInv d ∈ M.ulDarts then 1 else 0)

theorem pathCycle_edgeInv (P : List (Fin N)) (d : Fin N) :
    pathCycle M P (M.edgeInv d) = pathCycle M P d := by
  unfold pathCycle
  rw [M.edgeInv_invol]; ring

/-- The cycle of the mod-two edge space. -/
def pathCycleEdges (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) :
    EdgeSpace M.toCombinatorialMap :=
  Quotient.lift (pathCycle M P) (by
    intro a b hab
    rcases (CombinatorialMap.edgeInv_sameCycle_iff M.toCombinatorialMap a b).mp hab with h | h
    · rw [h]
    · rw [h]; exact (pathCycle_edgeInv P a).symm)

theorem pathCycleEdges_vertexBoundary (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {P : List (Fin N)} (hPt : IsDartPathFromTo M s t P) (hn : P.Nodup) :
    vertexBoundary M.toCombinatorialMap (pathCycleEdges M P) = 0 := by
  funext v
  show ∑ d : Fin N, (if vertexClass M.toCombinatorialMap d = v then
    pathCycle M P d else 0) = 0
  set Tv : MapVertex M → ZMod 2 := fun w => if w = v then 1 else 0 with hTv
  have e0 : ∀ d, (if vertexClass M.toCombinatorialMap d = v then pathCycle M P d else 0) =
      Tv (dartTailVertex M d) * pathCycle M P d := by
    intro d
    have hv : vertexClass M.toCombinatorialMap d = dartTailVertex M d := rfl
    rw [hv]
    by_cases h : dartTailVertex M d = v <;> simp [hTv, h]
  simp_rw [e0]
  set X : Fin N → ZMod 2 := fun d => (if d ∈ P then 1 else 0) + (if d ∈ M.ulDarts then 1 else 0)
    with hX
  have hpc : ∀ d, pathCycle M P d = X d + X (M.edgeInv d) := by
    intro d; simp only [pathCycle, hX]; ring
  have hsecond : ∑ d : Fin N, Tv (dartTailVertex M d) * X (M.edgeInv d) =
      ∑ d : Fin N, Tv (dartTailVertex M (M.edgeInv d)) * X d := by
    rw [← Equiv.sum_comp M.toCombinatorialMap.edgeInv
      (fun d => Tv (dartTailVertex M (M.edgeInv d)) * X d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [M.edgeInv_invol]
  have hz2' : ∀ a b : ZMod 2, a - b = a + b := by decide
  have e2 : ∑ d : Fin N, Tv (dartTailVertex M d) * pathCycle M P d =
      ∑ d : Fin N, (if d ∈ P then pdiff M Tv d else 0) +
        ∑ d : Fin N, (if d ∈ M.ulDarts then pdiff M Tv d else 0) := by
    simp_rw [hpc, mul_add]
    rw [Finset.sum_add_distrib, hsecond, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : pdiff M Tv d = Tv (dartTailVertex M (M.edgeInv d)) + Tv (dartTailVertex M d) := by
      show Tv _ - Tv _ = _
      exact hz2' _ _
    rw [this]
    by_cases h1 : d ∈ P <;> by_cases h2 : d ∈ M.ulDarts <;> simp [hX, h1, h2] <;> ring
  rw [e2, sum_path_ite Tv hPt hn, sum_ulDarts hB hs ht Tv]
  exact CharTwo.add_self_eq_zero _

/-- The planar side colouring of a bipolar map along a simple source-sink path. -/
theorem side_coloring (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    ∃ side : Fin N → Bool,
      (∀ d, d ∈ M.ulDarts ∨ d ∈ P → side d = true) ∧
      (∀ d, d ∈ M.lrDarts ∨ M.edgeInv d ∈ P → side d = false) ∧
      (∀ d, ¬ M.IsOuter d → side (M.toCombinatorialMap.faceSucc d) = side d) ∧
      (∀ d, ¬ (d ∈ P ∨ M.edgeInv d ∈ P) → side (M.edgeInv d) = side d) := by
  obtain ⟨s, t, hs, ht, hPt, hsimp⟩ := hP
  have hn := IsSimplePath.nodup hsimp
  have hm := hB.noMissing
  have hPtail : ∀ p ∈ P, M.tail p := fun p hp => (hPt.1.1 p hp).2
  obtain ⟨S0, hS0⟩ := planar_cycle_eq_faceBoundary M.toCombinatorialMap hB.planar
    (pathCycleEdges M P) (pathCycleEdges_vertexBoundary hB hs ht hPt hn)
  set c0 : ZMod 2 := S0 (faceClass M.toCombinatorialMap M.outer) with hc0
  set S : FaceSpace M.toCombinatorialMap := S0 + c0 • (1 : FaceSpace M.toCombinatorialMap)
    with hS
  have hSb : faceBoundary M.toCombinatorialMap S = pathCycleEdges M P := by
    rw [hS, map_add, map_smul, faceBoundary_one, hS0]; simp
  set sv : Fin N → ZMod 2 := fun d => S (faceClass M.toCombinatorialMap d) with hsv
  have hφ : ∀ y, sv (M.toCombinatorialMap.faceSucc y) = sv y := by
    intro y
    simp only [hsv]
    congr 1
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
  have hout : ∀ d, M.IsOuter d → sv d = 0 := by
    intro d hd
    have : faceClass M.toCombinatorialMap d = faceClass M.toCombinatorialMap M.outer :=
      (Quotient.sound hd).symm
    simp only [hsv, this, hS, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hc0]
    exact CharTwo.add_self_eq_zero _
  have hE : ∀ d, sv d + sv (M.edgeInv d) = pathCycle M P d := by
    intro d
    have := congrFun hSb (edgeClass M.toCombinatorialMap d)
    rw [faceBoundary_apply] at this
    exact this
  have hsign := sign_of_edge_eq hB hs ht hPt hn sv hφ hout hE
  have houtcases : ∀ d, M.IsOuter d → (d ∈ M.ulDarts ∨ d ∈ M.lrDarts) := by
    intro d hd
    by_cases ht : M.tail d
    · exact Or.inl ⟨hm d, ht, hd⟩
    · exact Or.inr ⟨hm d, ht, hd⟩
  refine ⟨fun d => if M.IsOuter d then decide (d ∈ M.ulDarts) else decide (sv d = 1),
    ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases hd with hd | hd
    · simp [ulDarts_outer hd, hd]
    · by_cases ho : M.IsOuter d
      · have : d ∈ M.ulDarts := ⟨hm d, hPtail d hd, ho⟩
        simp [ho, this]
      · simp [ho, hsign d hd ho]
  · intro d hd
    rcases hd with hd | hd
    · have : d ∉ M.ulDarts := fun h' => hd.2.1 (ulDarts_tail h')
      simp [hd.2.2, this]
    · have hnt : ¬ M.tail d := by
        have := FaceShape.tail_edgeInv hm (M.edgeInv d)
        rw [M.edgeInv_invol] at this
        have h2 := hPtail _ hd
        tauto
      have hdU : d ∉ M.ulDarts := fun h' => hnt (ulDarts_tail h')
      by_cases ho : M.IsOuter d
      · simp [ho, hdU]
      · have e := hE (M.edgeInv d)
        have e' := hE d
        have hp : M.edgeInv d ∈ P := hd
        have hdP : d ∉ P := fun h' => hnt (hPtail _ h')
        by_cases h1 : M.IsOuter (M.edgeInv d)
        swap
        · have h1' := hsign _ hp h1
          have hdU' : M.edgeInv d ∉ M.ulDarts := fun h' => h1 (ulDarts_outer h')
          simp only [pathCycle, hp, hdP, hdU, hdU', ite_true, ite_false, zero_add, add_zero]
            at e'
          have : sv d = 0 := by
            have := e'; rw [h1'] at this
            revert this; generalize sv d = x; revert x; decide
          simp [ho, this]
        · have h0 := hout _ h1
          have hdU' : M.edgeInv d ∈ M.ulDarts := ⟨hm _, hPtail _ hp, h1⟩
          simp only [pathCycle, hp, hdP, hdU, hdU', ite_true, ite_false, zero_add, add_zero] at e'
          have : sv d = 0 := by
            rw [h0] at e'
            revert e'; generalize sv d = x; revert x; decide
          simp [ho, this]
  · intro d hd
    have hd' : ¬ M.IsOuter (M.toCombinatorialMap.faceSucc d) := fun h' => hd ((outer_faceSucc_iff d).mp h')
    simp [hd, hd', hφ]
  · intro d hd
    push_neg at hd
    obtain ⟨hdP, hαP⟩ := hd
    have e := hE d
    simp only [pathCycle, hdP, hαP, ite_false, zero_add] at e
    have hdsum := e
    by_cases ho1 : M.IsOuter d <;> by_cases ho2 : M.IsOuter (M.edgeInv d)
    · have h1 := hout _ ho1
      have h2 := hout _ ho2
      rw [h1, h2] at e
      have hue : (if d ∈ M.ulDarts then (1 : ZMod 2) else 0) =
          (if M.edgeInv d ∈ M.ulDarts then 1 else 0) := by
        revert e; generalize (if d ∈ M.ulDarts then (1 : ZMod 2) else 0) = x
        generalize (if M.edgeInv d ∈ M.ulDarts then (1 : ZMod 2) else 0) = y
        revert x y; decide
      have : d ∈ M.ulDarts ↔ M.edgeInv d ∈ M.ulDarts := by
        by_cases a : d ∈ M.ulDarts <;> by_cases b : M.edgeInv d ∈ M.ulDarts <;> simp_all
      simp [ho1, ho2, this]
    · have h1 := hout _ ho1
      have hαU : M.edgeInv d ∉ M.ulDarts := fun h' => ho2 (ulDarts_outer h')
      simp only [hαU, ite_false, add_zero] at e
      rw [h1] at e
      have hv : sv (M.edgeInv d) = (if d ∈ M.ulDarts then 1 else 0) := by
        revert e; generalize sv (M.edgeInv d) = x
        generalize (if d ∈ M.ulDarts then (1 : ZMod 2) else 0) = y; revert x y; decide
      by_cases hdu : d ∈ M.ulDarts <;> simp [ho1, ho2, hdu, hv]
    · have h2 := hout _ ho2
      have hdU : d ∉ M.ulDarts := fun h' => ho1 (ulDarts_outer h')
      simp only [hdU, ite_false, zero_add] at e
      rw [h2] at e
      have hv : sv d = (if M.edgeInv d ∈ M.ulDarts then 1 else 0) := by
        revert e; generalize sv d = x
        generalize (if M.edgeInv d ∈ M.ulDarts then (1 : ZMod 2) else 0) = y; revert x y; decide
      by_cases hdu : M.edgeInv d ∈ M.ulDarts <;> simp [ho1, ho2, hdu, hv]
    · have hdU : d ∉ M.ulDarts := fun h' => ho1 (ulDarts_outer h')
      have hαU : M.edgeInv d ∉ M.ulDarts := fun h' => ho2 (ulDarts_outer h')
      simp only [hdU, hαU, ite_false, add_zero] at e
      have := zmod2_eq_of_add_eq_zero _ _ e
      simp [ho1, ho2, this]

end CutGlue

end BipolarBusemann

end
