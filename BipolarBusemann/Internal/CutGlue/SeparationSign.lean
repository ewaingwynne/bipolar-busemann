module

public import BipolarBusemann.Internal.CutGlue.SeparationRun

/-!
# The sign of a mod-two face colouring along a source-sink path (packet CG2, part 3)

Let `sv` be a `ZMod 2`-valued function on darts which is invariant under the face permutation,
vanishes on the external face and whose jump across every edge is the mod-two indicator of
`P + ulDarts` (this is the situation produced by the cycle space `PlanarFaceCycleSpace`).  Then
`sv = 1` on every internal dart of `P` (`sign_of_edge_eq`): the face on the left of the path is the
one enclosed with the left outer arc.  The proof is a potential-flow computation via the discrete
Stokes lemma `stokes_tail`; no sector analysis around vertices is needed.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem ulDarts_outer {d : Fin N} (h : d ∈ M.ulDarts) : M.IsOuter d := h.2.2

theorem ulDarts_tail {d : Fin N} (h : d ∈ M.ulDarts) : M.tail d := h.2.1

theorem zmod2_jump (a b : ZMod 2) (h : a + b = 1) :
    ((if a = 1 then (1 : ℤ) else 0) - (if b = 1 then 1 else 0)) =
      2 * (if a = 1 then (1 : ℤ) else 0) - 1 := by
  revert a b; decide

theorem zmod2_eq_of_add_eq_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

theorem sign_of_edge_eq (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {P : List (Fin N)} (hPt : IsDartPathFromTo M s t P) (hn : P.Nodup)
    (sv : Fin N → ZMod 2) (hφ : ∀ y, sv (M.toCombinatorialMap.faceSucc y) = sv y)
    (hout : ∀ d, M.IsOuter d → sv d = 0)
    (hE : ∀ d, sv d + sv (M.edgeInv d) =
      (if d ∈ P then 1 else 0) + (if M.edgeInv d ∈ P then 1 else 0) +
      (if d ∈ M.ulDarts then 1 else 0) + (if M.edgeInv d ∈ M.ulDarts then 1 else 0)) :
    ∀ p ∈ P, ¬ M.IsOuter p → sv p = 1 := by
  have hm := hB.noMissing
  obtain ⟨h, hpot⟩ := exists_potential M hB.acyclic
  set δ := pdiff M h with hδ
  have hPtail : ∀ p ∈ P, M.tail p := fun p hp => (hPt.1.1 p hp).2
  have hpos : ∀ y, M.tail y → 0 < δ y := fun y hy => pdiff_pos hpot hm hy
  set A : Fin N → ℤ := fun y => if sv y = 1 then 1 else 0 with hA
  have hAφ : ∀ y, A (M.toCombinatorialMap.faceSucc y) = A y := by
    intro y; simp [hA, hφ]
  have hst := stokes_tail hm h A hAφ
  -- pointwise decomposition
  have hterm : ∀ z, (if M.tail z then δ z * (A z - A (M.edgeInv z)) else 0) =
      (if z ∈ P ∧ z ∉ M.ulDarts then δ z * (2 * A z - 1) else 0) -
        (if z ∈ M.ulDarts ∧ z ∉ P then δ z else 0) := by
    intro z
    by_cases hz : M.tail z
    · have hnαz : ¬ M.tail (M.edgeInv z) := by
        have := FaceShape.tail_edgeInv hm z; tauto
      have hαP : M.edgeInv z ∉ P := fun h' => hnαz (hPtail _ h')
      have hαU : M.edgeInv z ∉ M.ulDarts := fun h' => hnαz (ulDarts_tail h')
      have e := hE z
      simp only [hαP, hαU, ite_false, add_zero] at e
      by_cases hzP : z ∈ P <;> by_cases hzU : z ∈ M.ulDarts
      · simp only [hzP, hzU, ite_true] at e
        have : sv z = sv (M.edgeInv z) := zmod2_eq_of_add_eq_zero _ _ (by rw [e]; decide)
        simp [hz, hzP, hzU, hA, this]
      · simp only [hzP, hzU, ite_true, ite_false, add_zero] at e
        have := zmod2_jump _ _ e
        simp [hz, hzP, hzU, hA]
        rw [this]
        left; split_ifs <;> norm_num
      · simp only [hzP, hzU, ite_true, ite_false, zero_add] at e
        have h0 := hout z (ulDarts_outer hzU)
        have h1 : sv (M.edgeInv z) = 1 := by rw [h0] at e; simpa using e
        simp [hz, hzP, hzU, hA, h0, h1]
      · simp only [hzP, hzU, ite_false, add_zero] at e
        have : sv z = sv (M.edgeInv z) := zmod2_eq_of_add_eq_zero _ _ e
        simp [hz, hzP, hzU, hA, this]
    · have h1 : z ∉ P := fun h' => hz (hPtail _ h')
      have h2 : z ∉ M.ulDarts := fun h' => hz (ulDarts_tail h')
      simp [hz, h1, h2]
  have hst2 : ∑ z : Fin N, ((if z ∈ P ∧ z ∉ M.ulDarts then δ z * (2 * A z - 1) else 0) -
      (if z ∈ M.ulDarts ∧ z ∉ P then δ z else 0)) = 0 :=
    (Finset.sum_congr rfl fun z _ => (hterm z).symm).trans hst
  rw [Finset.sum_sub_distrib] at hst2
  -- chain sums
  have hsP := sum_path_ite h hPt hn
  have hsU := sum_ulDarts hB hs ht h
  have e1 : ∑ z : Fin N, (if z ∈ P ∧ z ∉ M.ulDarts then δ z else 0) =
      ∑ z : Fin N, (if z ∈ M.ulDarts ∧ z ∉ P then δ z else 0) := by
    have a1 : ∀ z, (if z ∈ P ∧ z ∉ M.ulDarts then δ z else 0) =
        (if z ∈ P then δ z else 0) - (if z ∈ P ∧ z ∈ M.ulDarts then δ z else 0) := by
      intro z; by_cases h1 : z ∈ P <;> by_cases h2 : z ∈ M.ulDarts <;> simp [h1, h2]
    have a2 : ∀ z, (if z ∈ M.ulDarts ∧ z ∉ P then δ z else 0) =
        (if z ∈ M.ulDarts then δ z else 0) - (if z ∈ P ∧ z ∈ M.ulDarts then δ z else 0) := by
      intro z; by_cases h1 : z ∈ P <;> by_cases h2 : z ∈ M.ulDarts <;> simp [h1, h2]
    simp_rw [a1, a2]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [hsP, hsU]
  have hsum : ∑ z : Fin N, (if z ∈ P ∧ z ∉ M.ulDarts then 2 * (δ z * (A z - 1)) else 0) = 0 := by
    have : ∑ z : Fin N, (if z ∈ P ∧ z ∉ M.ulDarts then 2 * (δ z * (A z - 1)) else 0) =
        ∑ z : Fin N, (if z ∈ P ∧ z ∉ M.ulDarts then δ z * (2 * A z - 1) else 0) -
          ∑ z : Fin N, (if z ∈ P ∧ z ∉ M.ulDarts then δ z else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hc : z ∈ P ∧ z ∉ M.ulDarts <;> simp [hc] <;> ring
    rw [this, e1]; linarith
  have hnonpos : ∀ z ∈ (Finset.univ : Finset (Fin N)),
      (if z ∈ P ∧ z ∉ M.ulDarts then 2 * (δ z * (A z - 1)) else 0) ≤ 0 := by
    intro z _
    by_cases hc : z ∈ P ∧ z ∉ M.ulDarts
    · rw [if_pos hc]
      have := hpos z (hPtail z hc.1)
      have hA1 : A z ≤ 1 := by simp only [hA]; split_ifs <;> norm_num
      nlinarith
    · rw [if_neg hc]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum
  intro p hp hpo
  have hpU : p ∉ M.ulDarts := fun h' => hpo (ulDarts_outer h')
  have := hz p (Finset.mem_univ p)
  rw [if_pos ⟨hp, hpU⟩] at this
  have hd := hpos p (hPtail p hp)
  have hA1 : A p - 1 = 0 := by
    rcases mul_eq_zero.mp (by linarith : δ p * (A p - 1) = 0) with h0 | h0
    · exact absurd h0 hd.ne'
    · exact h0
  by_contra hne
  simp [hA, hne] at hA1

end CutGlue

end BipolarBusemann

end
