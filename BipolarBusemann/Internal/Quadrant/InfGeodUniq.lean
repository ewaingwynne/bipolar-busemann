module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodSides
public import BipolarBusemann.Internal.Quadrant.FinGeodSym
public import BipolarBusemann.Internal.CutGlue.SideSets

/-!
# Antisymmetry of the closed sides of simple source-sink paths (packet G4c, part 3)

`ssPath_eq_of_sides`: two simple source-sink paths of a bipolar map, each lying in the closed
`c`-side of the other, are equal.  It is the finite step of the uniqueness of the `q`-most geodesic.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- Two directed dart paths from `s` to the sink with distinct tails, the first contained in the
second, are equal. -/
theorem dartPath_eq_of_subset {t : MapVertex M} (hsnk : IsSinkV M t) :
    ∀ (A B : List (Fin N)) {s : MapVertex M}, IsDartPathFromTo M s t A → IsDartPathFromTo M s t B →
      (A.map (dartTailVertex M)).Nodup → (B.map (dartTailVertex M)).Nodup →
      (∀ d ∈ A, d ∈ B) → A = B := by
  intro A
  induction A with
  | nil =>
    intro B s hA hB _ hBn _
    have hst : s = t := hA.2.2.2 rfl
    cases B with
    | nil => rfl
    | cons b B' =>
      exfalso
      have hb1 : dartTailVertex M b = s := hB.2.1 b (by simp)
      exact hsnk ⟨dartHeadVertex M b, b, (hB.1.1 b (by simp)).1, (hB.1.1 b (by simp)).2,
        hb1.trans hst, rfl⟩
  | cons a A' ih =>
    intro B s hA hB hAn hBn hsub
    have ha1 : dartTailVertex M a = s := hA.2.1 a (by simp)
    cases B with
    | nil => exact absurd (hsub a (by simp)) (by simp)
    | cons b B' =>
      have hb1 : dartTailVertex M b = s := hB.2.1 b (by simp)
      have hab : a = b := by
        have haB : a ∈ b :: B' := hsub a (by simp)
        exact List.inj_on_of_nodup_map hBn haB (by simp) (ha1.trans hb1.symm)
      subst hab
      have hA2 : IsDartPathFromTo M s t ([a] ++ A') := hA
      have hB2 : IsDartPathFromTo M s t ([a] ++ B') := hB
      obtain ⟨v1, h1a, h1b⟩ := (isDartPathFromTo_append_iff s t [a] A').mp hA2
      obtain ⟨v2, h2a, h2b⟩ := (isDartPathFromTo_append_iff s t [a] B').mp hB2
      have e1 : dartHeadVertex M a = v1 := h1a.2.2.1 a (by simp)
      have e2 : dartHeadVertex M a = v2 := h2a.2.2.1 a (by simp)
      have hv : v1 = v2 := e1.symm.trans e2
      subst hv
      congr 1
      refine ih B' h1b h2b (List.nodup_cons.mp hAn).2 (List.nodup_cons.mp hBn).2 ?_
      intro d hd
      have hdB : d ∈ a :: B' := hsub d (by simp [hd])
      rcases List.mem_cons.mp hdB with h | h
      · exfalso
        subst h
        exact (List.nodup_cons.mp hAn).1 (List.mem_map.mpr ⟨d, hd, rfl⟩)
      · exact h

/-- Two simple source-sink paths, each in the closed `c`-side of the other, coincide. -/
theorem ssPath_eq_of_sides (hb : IsBipolar M) {P Q : List (Fin N)} (hP : IsSSPath M P)
    (hQ : IsSSPath M Q) (c : Bool) (h1 : ∀ d ∈ P, d ∈ SideDarts M Q c)
    (h2 : ∀ d ∈ Q, d ∈ SideDarts M P c) : P = Q := by
  have h3 := sym_sideDarts hb hP hQ c h2
  have hsub : ∀ d ∈ P, d ∈ Q := by
    intro d hd
    have hint : d ∈ SideDarts M Q true ∩ SideDarts M Q false := by
      cases c
      · exact ⟨by simpa using h3 d hd, h1 d hd⟩
      · exact ⟨h1 d hd, by simpa using h3 d hd⟩
    rw [sideDarts_inter hb hQ] at hint
    rcases hint with h | h
    · exact h
    · exfalso
      obtain ⟨sP, tP, -, -, hPp, -⟩ := hP
      obtain ⟨sQ, tQ, -, -, hQp, -⟩ := hQ
      have ht1 := (hPp.1.1 d hd).2
      have ht2 := (hQp.1.1 _ h).2
      exact (FaceShape.tail_edgeInv hb.noMissing d).mp ht2 ht1
  obtain ⟨sP, tP, hsP, htP, hPp, hPs⟩ := hP
  obtain ⟨sQ, tQ, hsQ, htQ, hQp, hQs⟩ := hQ
  obtain ⟨s0, -, hs0⟩ := hb.exists_source
  obtain ⟨t0, -, ht0⟩ := hb.exists_sink
  have e1 : sP = sQ := (hs0 _ hsP).trans (hs0 _ hsQ).symm
  have e2 : tP = tQ := (ht0 _ htP).trans (ht0 _ htQ).symm
  subst e1 e2
  exact dartPath_eq_of_subset htP P Q hPp hQp (List.nodup_append.mp hPs.2).1
    (List.nodup_append.mp hQs.2).1 hsub

end BipolarBusemann.Internal.Quadrant

end
