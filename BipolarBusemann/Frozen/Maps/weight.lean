/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.faceType
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weightRep

/-!
# `weight`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- The weight `∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of a class `m ∈ M_{n,ℓ,r}` (`paper.txt:L190-206`).  It is
the `Quotient.lift` of `weightRep`; the proof that `weightRep` is constant on isomorphism classes
transports faces, face types and the external face along the isomorphism. -/
def weight (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} : Mnlr n ℓ r → ℝ≥0 :=
  Quotient.lift (fun M : Rep n ℓ r => weightRep ω M) (by
    intro M M' hh
    obtain ⟨h⟩ := hh
    change DIso M.1 M'.1 at h
    have hc : ∀ x, h.e (M.1.toCombinatorialMap.faceSucc x) = M'.1.toCombinatorialMap.faceSucc (h.e x) := by
      intro x
      simp only [CombinatorialMap.faceSucc, Equiv.Perm.mul_apply]
      rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
      simp [h.edgeInv]
    have key : ∀ x y : Fin (2 * n), M.1.toCombinatorialMap.faceSucc.SameCycle x y ↔
        M'.1.toCombinatorialMap.faceSucc.SameCycle (h.e x) (h.e y) := by
      have hg : M'.1.toCombinatorialMap.faceSucc = h.e.permCongrHom M.1.toCombinatorialMap.faceSucc := by
        ext z
        have := hc (h.e.symm z)
        simp only [Equiv.apply_symm_apply] at this
        simp [Equiv.permCongrHom, this]
      intro x y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [hg, ← map_zpow]
        simp [Equiv.permCongrHom]
      · rintro ⟨i, hi⟩
        refine ⟨i, h.e.injective ?_⟩
        rw [← hi, hg, ← map_zpow]
        simp [Equiv.permCongrHom]
    have hty : ∀ d, faceType M.1 M.2.1.noMissing d = faceType M'.1 M'.2.1.noMissing (h.e d) := by
      intro d
      unfold faceType
      congr 1
      · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
        rw [key, h.tail]
      · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
        rw [key, h.tail]
    have hcnt : ∀ a b, faceCount M.1 M.2.1.noMissing a b = faceCount M'.1 M'.2.1.noMissing a b := by
      intro a b
      unfold faceCount
      let eq : CombinatorialMap.FaceQuotient M.1.toCombinatorialMap ≃ CombinatorialMap.FaceQuotient M'.1.toCombinatorialMap :=
        Quotient.congr h.e fun x y => key x y
      refine Nat.card_congr (eq.subtypeEquiv fun q => ?_)
      induction q using Quotient.inductionOn with
      | _ d0 =>
        constructor
        · rintro ⟨d, hd, ho, ht⟩
          refine ⟨h.e d, ?_, fun ho' => ho ((h.outer d).2 ho'), by rw [← hty d]; exact ht⟩
          have hd' : Quotient.mk _ d = Quotient.mk _ d0 := hd
          have := Quotient.exact hd'
          exact Quotient.sound ((key d d0).1 this)
        · rintro ⟨d', hd', ho', ht'⟩
          refine ⟨h.e.symm d', ?_, fun ho => ho' (by simpa using (h.outer (h.e.symm d')).1 ho), ?_⟩
          · have := Quotient.exact hd'
            refine Quotient.sound ((key _ _).2 ?_)
            rw [Equiv.apply_symm_apply]
            exact this
          · rw [hty]; simpa using ht'
    unfold weightRep
    exact finprod_congr fun p => by rw [hcnt])

end BipolarBusemann

end

end
