module

public import BipolarBusemann.Internal.CutGlue.LConnFaces

/-!
# L-connectedness: the frozen sides are the colour classes (packet CG3, part 2)

For a bipolar map and a simple source-sink path `P` with side colouring `side`
(`IsSideColouring`), every internal dart of colour `true` (resp. `false`) lies in a face of
`LeftFaces M P` (resp. `RightFaces M P`).  This is the design's "risk 1": the frozen closures
`LeftFaces`/`RightFaces` never pass through the external face, while the colouring is seeded there.

Proof: a set `X` of darts of colour-`true` internal faces not reached from `P` is stable under the
face permutation, and also under `α` unless the reverse dart lies on the outer arc `ulDarts`; the
discrete Stokes lemma `stokes_tail` (acyclicity) shows no such boundary dart exists, so `X` is
stable under `α` too, hence empty by connectedness (it misses the external face).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- Core of L-conn: a face-saturated set of internal darts, with no forward boundary dart in the
sense `h1`, is empty. -/
theorem lconn_core_left (hB : IsBipolar M) (X : Fin N → Prop)
    (hφ : ∀ y, X (M.toCombinatorialMap.faceSucc y) ↔ X y) (hout : ∀ y, X y → ¬ M.IsOuter y)
    (h1 : ∀ z, M.tail z → ¬ (X z ∧ ¬ X (M.edgeInv z))) : ∀ x, ¬ X x := by
  have hm := hB.noMissing
  obtain ⟨h, hpot⟩ := exists_potential M hB.acyclic
  set A : Fin N → ℤ := fun y => if X y then 1 else 0 with hA
  have hAφ : ∀ y, A (M.toCombinatorialMap.faceSucc y) = A y := by
    intro y; simp only [hA]; simp [hφ]
  have hst := stokes_tail hm h A hAφ
  have hnp : ∀ z ∈ (Finset.univ : Finset (Fin N)),
      (if M.tail z then pdiff M h z * (A z - A (M.edgeInv z)) else 0) ≤ 0 := by
    intro z _
    by_cases hz : M.tail z
    · rw [if_pos hz]
      have hp := pdiff_pos hpot hm hz
      by_cases hX : X z
      · have : X (M.edgeInv z) := by by_contra hc; exact h1 z hz ⟨hX, hc⟩
        simp [hA, hX, this]
      · have : A z - A (M.edgeInv z) ≤ 0 := by
          simp only [hA, hX, if_false]; split_ifs <;> norm_num
        nlinarith
    · rw [if_neg hz]
  have hz0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hst
  have h2 : ∀ z, M.tail z → X (M.edgeInv z) → X z := by
    intro z hz hαz
    by_contra hXz
    have := hz0 z (Finset.mem_univ z)
    rw [if_pos hz] at this
    have hp := pdiff_pos hpot hm hz
    have e : A z - A (M.edgeInv z) = -1 := by simp [hA, hXz, hαz]
    rw [e] at this; linarith
  have hαX : ∀ d, X d → X (M.edgeInv d) := by
    intro d hd
    by_cases ht : M.tail d
    · by_contra hc; exact h1 d ht ⟨hd, hc⟩
    · have : M.tail (M.edgeInv d) := by
        have := FaceShape.tail_edgeInv hm d; tauto
      have := h2 _ this (by rw [M.edgeInv_invol]; exact hd)
      exact this
  intro x hx
  have hφ' : ∀ y, X y → X (M.toCombinatorialMap.faceSucc y) := fun y hy => (hφ y).mpr hy
  have hall := eq_all_of_closed hB.planar.1 X hφ' hαX hx
  exact hout _ (hall M.outer) (Equiv.Perm.SameCycle.refl _ _)

/-- Mirror of `lconn_core_left`, for the right side (boundary darts are forward). -/
theorem lconn_core_right (hB : IsBipolar M) (X : Fin N → Prop)
    (hφ : ∀ y, X (M.toCombinatorialMap.faceSucc y) ↔ X y) (hout : ∀ y, X y → ¬ M.IsOuter y)
    (h1 : ∀ z, M.tail z → ¬ (¬ X z ∧ X (M.edgeInv z))) : ∀ x, ¬ X x := by
  have hm := hB.noMissing
  obtain ⟨h, hpot⟩ := exists_potential M hB.acyclic
  set A : Fin N → ℤ := fun y => if X y then 1 else 0 with hA
  have hAφ : ∀ y, A (M.toCombinatorialMap.faceSucc y) = A y := by
    intro y; simp only [hA]; simp [hφ]
  have hst := stokes_tail hm h A hAφ
  have hnp : ∀ z ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ (if M.tail z then pdiff M h z * (A z - A (M.edgeInv z)) else 0) := by
    intro z _
    by_cases hz : M.tail z
    · rw [if_pos hz]
      have hp := pdiff_pos hpot hm hz
      by_cases hX : X z
      · have : 0 ≤ A z - A (M.edgeInv z) := by
          simp only [hA, hX, if_true]; split_ifs <;> norm_num
        nlinarith
      · have : ¬ X (M.edgeInv z) := fun hc => h1 z hz ⟨hX, hc⟩
        simp [hA, hX, this]
    · rw [if_neg hz]
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hnp).mp hst
  have h2 : ∀ z, M.tail z → X z → X (M.edgeInv z) := by
    intro z hz hXz
    by_contra hαz
    have := hz0 z (Finset.mem_univ z)
    rw [if_pos hz] at this
    have hp := pdiff_pos hpot hm hz
    have e : A z - A (M.edgeInv z) = 1 := by simp [hA, hXz, hαz]
    rw [e] at this; linarith
  have hαX : ∀ d, X d → X (M.edgeInv d) := by
    intro d hd
    by_cases ht : M.tail d
    · exact h2 d ht hd
    · have : M.tail (M.edgeInv d) := by
        have := FaceShape.tail_edgeInv hm d; tauto
      by_contra hc
      exact h1 _ this ⟨hc, by rw [M.edgeInv_invol]; exact hd⟩
  intro x hx
  have hφ' : ∀ y, X y → X (M.toCombinatorialMap.faceSucc y) := fun y hy => (hφ y).mpr hy
  have hall := eq_all_of_closed hB.planar.1 X hφ' hαX hx
  exact hout _ (hall M.outer) (Equiv.Perm.SameCycle.refl _ _)

theorem lconn_left (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {side : Fin N → Bool}
    (hs : IsSideColouring M P side) {d : Fin N} (hd : ¬ M.IsOuter d) (hsd : side d = true) :
    faceOf M d ∈ LeftFaces M P := by
  have hm := hB.noMissing
  obtain ⟨s, t, -, -, hPt, -⟩ := hP
  have hPtail : ∀ p ∈ P, M.tail p := fun p hp => (hPt.1.1 p hp).2
  set X : Fin N → Prop := fun y => ¬ M.IsOuter y ∧ side y = true ∧ faceOf M y ∉ LeftFaces M P
    with hX
  by_contra hnot
  refine lconn_core_left hB X ?_ (fun y hy => hy.1) ?_ d ⟨hd, hsd, hnot⟩
  · intro y
    simp only [hX, outer_faceSucc_iff, faceOf_faceSucc]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      rwa [← hs.2.2.1 y a]
    · rintro ⟨a, b, c⟩
      exact ⟨a, by rw [hs.2.2.1 y a]; exact b, c⟩
  · intro z hz ⟨⟨hzo, hzs, hzF⟩, hαz⟩
    have hzP : z ∉ P := fun h' => hzF (mem_leftFaces_of_mem h' hzo)
    have hαP : M.edgeInv z ∉ P := fun h' => by
      have := hPtail _ h'
      have h3 := FaceShape.tail_edgeInv hm z
      tauto
    have hside : side (M.edgeInv z) = true := by
      rw [hs.2.2.2 z (by tauto)]; exact hzs
    by_cases hao : M.IsOuter (M.edgeInv z)
    · rcases outer_mem_arcs hm hao with hu | hl
      · have := ulDarts_tail hu
        have h3 := FaceShape.tail_edgeInv hm z
        tauto
      · have := hs.2.1 _ (Or.inl hl)
        rw [hside] at this; exact absurd this (by decide)
    · apply hαz
      refine ⟨hao, hside, fun hF => hzF ?_⟩
      exact leftFaces_of_adj hzo hzP hαP hao hF

theorem lconn_right (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) {side : Fin N → Bool}
    (hs : IsSideColouring M P side) {d : Fin N} (hd : ¬ M.IsOuter d) (hsd : side d = false) :
    faceOf M d ∈ RightFaces M P := by
  have hm := hB.noMissing
  obtain ⟨s, t, -, -, hPt, -⟩ := hP
  have hPtail : ∀ p ∈ P, M.tail p := fun p hp => (hPt.1.1 p hp).2
  set X : Fin N → Prop := fun y => ¬ M.IsOuter y ∧ side y = false ∧ faceOf M y ∉ RightFaces M P
    with hX
  by_contra hnot
  refine lconn_core_right hB X ?_ (fun y hy => hy.1) ?_ d ⟨hd, hsd, hnot⟩
  · intro y
    simp only [hX, outer_faceSucc_iff, faceOf_faceSucc]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      rwa [← hs.2.2.1 y a]
    · rintro ⟨a, b, c⟩
      exact ⟨a, by rw [hs.2.2.1 y a]; exact b, c⟩
  · intro z hz ⟨hnz, ⟨hαo, hαs, hαF⟩⟩
    -- `αz` is an internal dart of colour `false` outside `RightFaces`; `z` is forward.
    have hαP : M.edgeInv z ∉ P := fun h' => by
      have := hPtail _ h'
      have h3 := FaceShape.tail_edgeInv hm z
      tauto
    have hzP : z ∉ P := fun h' => hαF (mem_rightFaces_of_mem h' hαo)
    have hside : side z = false := by
      rw [← hs.2.2.2 z (by tauto)]; exact hαs
    by_cases hzo : M.IsOuter z
    · rcases outer_mem_arcs hm hzo with hu | hl
      · have := hs.1 _ (Or.inl hu)
        rw [hside] at this; exact absurd this (by decide)
      · have := hl.2.1; exact this hz
    · apply hnz
      refine ⟨hzo, hside, fun hF => hαF ?_⟩
      exact rightFaces_of_adj hαo hαP (by rw [M.edgeInv_invol]; exact hzP)
        (by rw [M.edgeInv_invol]; exact hzo) (by rw [M.edgeInv_invol]; exact hF)

end CutGlue

end BipolarBusemann

end
