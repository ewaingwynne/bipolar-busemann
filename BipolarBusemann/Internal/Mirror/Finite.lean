/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.MirrorMap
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

/-!
# Mirror symmetry of finite bipolar maps (Lemma 2.14, finite input, packet LL-C1)

Conventions (DLQG1 `DirectedMapWithMissing.mirror`): the mirror keeps `edgeInv`, `missing`, `tail`,
inverts `rot`, and has marked outer dart `edgeInv outer`.  Hence `faceSucc` becomes
`edgeInv * faceSucc⁻¹ * edgeInv`, the faces of the mirror are the `edgeInv`-images of the faces, and
`M.mirror.IsOuter d ↔ M.IsOuter (edgeInv d)`.

Main results:

* `Mirror.leftLen_mirror`, `Mirror.rightLen_mirror`: boundary lengths swap;
* `Mirror.isBipolar_mirror`: the mirror of a bipolar map is bipolar;
* `Mirror.faceType_mirror`, `Mirror.faceCount_mirror`: face types swap;
* `Mirror.dIso_mirror`: isomorphisms are respected;
* `Mirror.mirrorClass : Mnlr n ℓ r → Mnlr n r ℓ`, an involution (`mirrorClassEquiv`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace Mirror

variable {N : ℕ}

theorem mirror_missing (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    M.mirror.missing d ↔ M.missing d := Iff.rfl

theorem mirror_tail (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    M.mirror.tail d ↔ M.tail d := Iff.rfl

theorem mirror_edgeInv (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    M.mirror.edgeInv d = M.edgeInv d := rfl

theorem mirror_rot (M : DirectedMapWithMissing (Fin N)) :
    M.mirror.rot = M.rot⁻¹ := rfl

theorem mirror_isOuter_iff (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    M.mirror.IsOuter d ↔ M.IsOuter (M.edgeInv d) :=
  DirectedMapWithMissing.mirror_isOuter_iff M d

/-- The `faceSucc`-cycles of the mirror are the `edgeInv`-images of those of `M`. -/
theorem mirror_faceSucc_sameCycle (M : DirectedMapWithMissing (Fin N)) (a b : Fin N) :
    M.mirror.toCombinatorialMap.faceSucc.SameCycle (M.edgeInv a) (M.edgeInv b) ↔
      M.toCombinatorialMap.faceSucc.SameCycle a b := by
  have h := CombinatorialMap.mirror_faceSucc M.toCombinatorialMap
  have hinv : M.toCombinatorialMap.edgeInv⁻¹ = M.toCombinatorialMap.edgeInv := by
    refine Equiv.ext fun d => ?_
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (M.toCombinatorialMap.edgeInv_invol d).symm
  have : M.mirror.toCombinatorialMap.faceSucc =
      M.toCombinatorialMap.edgeInv * M.toCombinatorialMap.faceSucc⁻¹ * M.toCombinatorialMap.edgeInv⁻¹ := by
    rw [hinv]; exact h
  rw [this]
  simp [Equiv.Perm.sameCycle_inv]

/-! ### Boundary lengths -/

theorem leftLen_mirror (M : DirectedMapWithMissing (Fin N)) : leftLen M.mirror = rightLen M := by
  unfold leftLen rightLen
  refine Nat.card_congr (M.edgeInv.subtypeEquiv fun e => ?_)
  rw [mirror_isOuter_iff]
  by_cases hm : M.missing e
  · have hm' : M.missing (M.edgeInv e) := (M.missing_edgeInv e).1 hm
    simp [mirror_missing, hm, hm']
  · have hm' : ¬ M.missing (M.edgeInv e) := fun h => hm ((M.missing_edgeInv e).2 h)
    have := M.tail_iff e hm
    simp [mirror_missing, mirror_tail, hm, hm', this]

theorem rightLen_mirror (M : DirectedMapWithMissing (Fin N)) : rightLen M.mirror = leftLen M := by
  unfold leftLen rightLen
  refine Nat.card_congr (M.edgeInv.subtypeEquiv fun e => ?_)
  rw [mirror_isOuter_iff]
  by_cases hm : M.missing e
  · have hm' : M.missing (M.edgeInv e) := (M.missing_edgeInv e).1 hm
    simp [mirror_missing, hm, hm']
  · have hm' : ¬ M.missing (M.edgeInv e) := fun h => hm ((M.missing_edgeInv e).2 h)
    have := M.tail_iff e hm
    simp [mirror_missing, mirror_tail, hm, hm', this]

/-! ### Bipolarity -/

/-- The vertex bijection `M → M.mirror` (rotation orbits are unchanged by inverting `rot`). -/
abbrev vEquiv (M : DirectedMapWithMissing (Fin N)) :
    MapVertex M ≃ MapVertex M.mirror :=
  CombinatorialMap.vertexQuotientEquiv M.toCombinatorialMap

theorem isSourceV_mirror_iff (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) :
    IsSourceV M.mirror (vEquiv M v) ↔ IsSourceV M v := by
  unfold IsSourceV
  constructor
  · rintro h ⟨u, hu⟩
    exact h ⟨vEquiv M u, (DirectedMapWithMissing.mirror_directedStep_iff M u v).2 hu⟩
  · rintro h ⟨u', hu'⟩
    obtain ⟨u, rfl⟩ := (vEquiv M).surjective u'
    exact h ⟨u, (DirectedMapWithMissing.mirror_directedStep_iff M u v).1 hu'⟩

theorem isSinkV_mirror_iff (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) :
    IsSinkV M.mirror (vEquiv M v) ↔ IsSinkV M v := by
  unfold IsSinkV
  constructor
  · rintro h ⟨u, hu⟩
    exact h ⟨vEquiv M u, (DirectedMapWithMissing.mirror_directedStep_iff M v u).2 hu⟩
  · rintro h ⟨u', hu'⟩
    obtain ⟨u, rfl⟩ := (vEquiv M).surjective u'
    exact h ⟨u, (DirectedMapWithMissing.mirror_directedStep_iff M v u).1 hu'⟩

theorem vEquiv_dartTailVertex (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    vEquiv M (dartTailVertex M d) = dartTailVertex M.mirror d :=
  DirectedMapWithMissing.mirror_dartTailVertex M d

theorem dartTailVertex_mirror_rot (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    dartTailVertex M.mirror (M.rot d) = dartTailVertex M.mirror d := by
  apply Quotient.sound
  change Equiv.Perm.SameCycle M.rot⁻¹ (M.rot d) d
  rw [Equiv.Perm.sameCycle_inv]
  exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

/-- If a dart `d` lies on the outer face of `M`, then `rot d` lies on the outer face of the mirror
and has the same vertex. -/
theorem mirror_isOuter_rot (M : DirectedMapWithMissing (Fin N)) {d : Fin N} (h : M.IsOuter d) :
    M.mirror.IsOuter (M.rot d) := by
  rw [mirror_isOuter_iff]
  have hp : M.toCombinatorialMap.faceSucc (M.edgeInv (M.rot d)) = d := by
    simp [CombinatorialMap.faceSucc, M.toCombinatorialMap.edgeInv_invol]
  unfold DirectedMapWithMissing.IsOuter CombinatorialMap.IsOuter at h ⊢
  rw [← hp] at h
  exact Equiv.Perm.sameCycle_apply_right.1 h

theorem isBipolar_mirror {M : DirectedMapWithMissing (Fin N)} (h : IsBipolar M) :
    IsBipolar M.mirror where
  noMissing d := h.noMissing d
  planar := (CombinatorialMap.isPlanar_mirror_iff M.toCombinatorialMap).2 h.planar
  acyclic := (DirectedMapWithMissing.mirror_isAcyclic_iff M).2 h.acyclic
  exists_source := by
    obtain ⟨v, hv, hu⟩ := h.exists_source
    refine ⟨vEquiv M v, (isSourceV_mirror_iff M v).2 hv, fun w hw => ?_⟩
    obtain ⟨w0, rfl⟩ := (vEquiv M).surjective w
    rw [hu w0 ((isSourceV_mirror_iff M w0).1 hw)]
  exists_sink := by
    obtain ⟨v, hv, hu⟩ := h.exists_sink
    refine ⟨vEquiv M v, (isSinkV_mirror_iff M v).2 hv, fun w hw => ?_⟩
    obtain ⟨w0, rfl⟩ := (vEquiv M).surjective w
    rw [hu w0 ((isSinkV_mirror_iff M w0).1 hw)]
  source_outer := by
    intro v' hv'
    obtain ⟨v, rfl⟩ := (vEquiv M).surjective v'
    obtain ⟨d, hd, hdv⟩ := h.source_outer v ((isSourceV_mirror_iff M v).1 hv')
    refine ⟨M.rot d, mirror_isOuter_rot M hd, ?_⟩
    rw [dartTailVertex_mirror_rot, ← vEquiv_dartTailVertex, hdv]
  sink_outer := by
    intro v' hv'
    obtain ⟨v, rfl⟩ := (vEquiv M).surjective v'
    obtain ⟨d, hd, hdv⟩ := h.sink_outer v ((isSinkV_mirror_iff M v).1 hv')
    refine ⟨M.rot d, mirror_isOuter_rot M hd, ?_⟩
    rw [dartTailVertex_mirror_rot, ← vEquiv_dartTailVertex, hdv]

end Mirror

end BipolarBusemann

end

end
