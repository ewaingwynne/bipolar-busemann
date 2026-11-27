/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `instFiniteDMap`: There are finitely many directed maps with missing edges on a given dart set `Fin N`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- There are finitely many directed maps with missing edges on a given dart set `Fin N`.  Source: `paper.txt:L547-556`. -/
instance instFiniteDMap (N : ℕ) : Finite (DirectedMapWithMissing (Fin N)) := by
  classical
  refine Finite.of_injective
    (fun M : DirectedMapWithMissing (Fin N) =>
      (M.edgeInv, M.rot, fun d => decide (M.missing d), fun d => decide (M.tail d), M.outer)) ?_
  rintro ⟨⟨e1, a1, b1, r1⟩, m1, mi1, t1, ti1, tm1, o1, mo1⟩
         ⟨⟨e2, a2, b2, r2⟩, m2, mi2, t2, ti2, tm2, o2, mo2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hm, ht, rfl⟩ := h
  have hm' : m1 = m2 := by
    funext d
    have := congrFun hm d
    simpa using this
  have ht' : t1 = t2 := by
    funext d
    have := congrFun ht d
    simpa using this
  subst hm' ht'
  rfl

end BipolarBusemann

end

end
