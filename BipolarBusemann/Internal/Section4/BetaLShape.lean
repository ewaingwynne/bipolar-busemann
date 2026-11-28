module

public import Mathlib
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Lemma 4.2 helpers (packet B2-pre): the leftmost out-dart around a vertex

For a map satisfying `FSHyp`, a non-pole vertex with an out-dart `x` and an in-dart `z` has, among its
out-darts, exactly one whose rotation neighbour is not an out-dart (`leftmost_out_unique`): from
`FaceShape.vertex_shape` (one out-block, one in-block).
-/

@[expose] public section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FaceShape

open Equiv Function

variable {D : Type*} [Fintype D] [DecidableEq D] {B : DirectedMapWithMissing D}

theorem leftmost_out_unique (hF : FSHyp B) {x z : D} (hx : B.tail x) (hz : ¬ B.tail z)
    (hxz : B.toCombinatorialMap.rot.SameCycle x z) :
    ∃ d, B.tail d ∧ B.toCombinatorialMap.rot.SameCycle x d ∧
      ¬ B.tail (B.toCombinatorialMap.rot d) ∧
      ∀ d', B.tail d' → B.toCombinatorialMap.rot.SameCycle x d' →
        ¬ B.tail (B.toCombinatorialMap.rot d') → d' = d := by
  have hm := hF.noMissing
  have hnk : ¬ IsSnk B (dartTailVertex B x) := (notSink_iff hm x).mpr ⟨x, Perm.SameCycle.refl _ _, hx⟩
  have hns : ¬ IsSrc B (dartTailVertex B x) := (notSource_iff hm x).mpr ⟨z, hxz, hz⟩
  obtain ⟨y, a, c, hy, hsh⟩ := vertex_shape hF x hns hnk
  set ρ := B.toCombinatorialMap.rot⁻¹ with hρ
  obtain ⟨ha, hc, hP, hout, hin⟩ := hsh
  have hPy : ρ^[a + c] y = y := by rw [← hP]; exact iterate_minimalPeriod
  have hrot : ∀ w, B.toCombinatorialMap.rot w = ρ⁻¹ w := fun w => by simp [hρ]
  -- the rotation neighbour of `y`
  have hry : B.toCombinatorialMap.rot y = ρ^[a + (c - 1)] y := by
    rw [hrot]
    have h1 : ρ (ρ^[a + (c - 1)] y) = y := by
      rw [← iterate_succ_apply' ρ, show (a + (c - 1)).succ = a + c by omega]; exact hPy
    have := congrArg (⇑ρ⁻¹) h1
    simpa using this.symm
  refine ⟨y, by simpa using hout 0 ha, hy, ?_, ?_⟩
  · rw [hry]; exact hin (c - 1) (by omega)
  · intro d' hd't hxd' hd'r
    have hyd : ρ.SameCycle y d' := by
      rw [hρ, Perm.sameCycle_inv]; exact (hy.symm.trans hxd')
    obtain ⟨i, hi⟩ := hyd.exists_nat_pow_eq
    have hi' : ρ^[i] y = d' := by rw [Perm.iterate_eq_pow]; exact hi
    have hmod : d' = ρ^[i % (a + c)] y := by
      rw [← hP, iterate_mod_minimalPeriod_eq, hi']
    set j := i % (a + c) with hj
    have hjl : j < a + c := Nat.mod_lt _ (by omega)
    by_cases hja : j < a
    · by_cases hj0 : j = 0
      · rw [hmod, hj0]; rfl
      · exfalso
        apply hd'r
        rw [hrot, hmod]
        have h1 : ρ⁻¹ (ρ^[j] y) = ρ^[j - 1] y := by
          have : ρ^[j] y = ρ (ρ^[j - 1] y) := by
            rw [← iterate_succ_apply' ρ, show (j - 1).succ = j by omega]
          rw [this]; simp
        rw [h1]; exact hout (j - 1) (by omega)
    · exfalso
      have := hin (j - a) (by omega)
      rw [show a + (j - a) = j by omega] at this
      rw [hmod] at hd't
      exact this hd't

end FaceShape

end BipolarBusemann

end
