module

public import Mathlib
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Corollaries of the face-shape lemma used by `peel` (packet K2, corollaries (1)-(3))

Stated for an arbitrary finite dart type and a map `M` satisfying `FSHyp` (a total orientation
`fwd` is `tail` of a map without missing edges), with `λ = l` a forward dart and `φ = faceSucc`,
`α = edgeInv`.  Note `φ (α l) = rot⁻¹ l`: it is the dart at the tail `s` of `l` just before `l`
in the rotation order, and `rot l` is the dart just after `l`.

* (1) `phi_eq_edgeInv_iff`, `rot_fixed_iff`: `φ l = α l` iff the head of `l` has degree one
  (pendant); `not_outer_edgeInv_of_tail_phi`: if `φ (α l)` is forward and `l` does not start at the
  source then the face of `α l` is not the external face.
* (2) `tail_phi_edgeInv_iff`, `source_tail_phi_edgeInv`: if the dart after `l` in the rotation order is
  backward, then `φ (α l)` is forward iff `s` has a second outgoing edge; at the source it is always
  forward.
* (3) `edgeInv_face_shape`: if `φ (α l)` is forward, the face cycle of `α l` starts at `φ (α l)`
  (forward run, then the backward run ending with `α l`); its two extremal corners are `α l` (at `s`,
  the bottom) and the last dart of the forward run (at the top).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace FaceShape

open CycleChanges Equiv

variable {D : Type*} [Fintype D] [DecidableEq D] {M : DirectedMapWithMissing D}

theorem phi_edgeInv_eq_rot_inv (M : DirectedMapWithMissing D) (l : D) :
    M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l) = M.toCombinatorialMap.rot⁻¹ l := by
  rw [phi_apply, M.toCombinatorialMap.edgeInv_invol]

/-- Corollary (1): `φ d = α d` iff the head of `d` carries no other dart. -/
theorem phi_eq_edgeInv_iff (M : DirectedMapWithMissing D) (d : D) :
    M.toCombinatorialMap.faceSucc d = M.toCombinatorialMap.edgeInv d ↔
      M.toCombinatorialMap.rot (M.toCombinatorialMap.edgeInv d) = M.toCombinatorialMap.edgeInv d := by
  rw [phi_apply]
  constructor
  · intro h
    have := congrArg M.toCombinatorialMap.rot h
    simpa using this.symm
  · intro h
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact h.symm

/-- A dart is fixed by the rotation iff its vertex has degree one. -/
theorem rot_fixed_iff (M : DirectedMapWithMissing D) (x : D) :
    M.toCombinatorialMap.rot x = x ↔ ∀ e, M.toCombinatorialMap.rot.SameCycle x e → e = x := by
  constructor
  · intro h e he
    obtain ⟨k, hk⟩ := he.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
  · intro h
    exact h _ ⟨1, by simp⟩

/-- Corollary (1): if `φ (α l)` is forward and `l` does not start at the source, then the face of
`α l` is not the external face. -/
theorem not_outer_edgeInv_of_tail_phi (hB : FSHyp M) {s t : MapVertex M} (hs : IsSrc M s)
    (ht : IsSnk M t) (hso : ∃ z, M.IsOuter z ∧ dartTailVertex M z = s)
    (hto : ∃ z, M.IsOuter z ∧ dartTailVertex M z = t) {l : D} (hl : M.tail l)
    (hφ : M.tail (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l)))
    (hne : dartTailVertex M l ≠ s) : ¬ M.IsOuter (M.toCombinatorialMap.edgeInv l) := by
  intro hout'
  obtain ⟨y, a, c, hout, hsh, hys, -⟩ := outer_shape_gen hB hs ht hso hto
  have hft : FT M.toCombinatorialMap.faceSucc M.tail (M.toCombinatorialMap.edgeInv l) :=
    ⟨fun h => (tail_edgeInv hB.noMissing l).mp h hl, hφ⟩
  have := hsh.ft_eq ((outer_iff_sameCycle hout _).mp hout') hft
  apply hne
  rw [← hys, ← this, vtx_phi, head_edgeInv]

/-- Corollary (2): `φ (α l) = rot⁻¹ l` is forward iff the tail of `l` has a second outgoing edge,
provided the dart `rot l` after `l` is backward. -/
theorem tail_phi_edgeInv_iff (hB : FSHyp M) {l : D} (hl : M.tail l)
    (hout : ¬ M.tail (M.toCombinatorialMap.rot l)) :
    M.tail (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l)) ↔
      ∃ o, o ≠ l ∧ M.toCombinatorialMap.rot.SameCycle l o ∧ M.tail o := by
  rw [phi_edgeInv_eq_rot_inv]
  constructor
  · intro h
    refine ⟨M.toCombinatorialMap.rot⁻¹ l, ?_, ⟨-1, by simp⟩, h⟩
    intro heq
    apply hout
    have : M.toCombinatorialMap.rot l = l := by
      have := congrArg M.toCombinatorialMap.rot heq
      simpa using this.symm
    rw [this]; exact hl
  · rintro ⟨o, hne, hc, ho⟩
    by_contra hn
    exact hne (unique_out_of_isolated hB hl hn hout hc ho)

/-- Corollary (2): at the source the dart `φ (α l)` is forward. -/
theorem source_tail_phi_edgeInv (hB : FSHyp M) {l : D}
    (hs : IsSrc M (dartTailVertex M l)) :
    M.tail (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l)) := by
  rw [phi_edgeInv_eq_rot_inv]
  exact source_all_tail hB.noMissing hs ⟨-1, by simp⟩

/-- Corollary (3): if `φ (α l)` is forward, the face cycle of `α l` is the forward run starting at
`φ (α l)` followed by a backward run ending with `α l`, and its extremal corners are exactly `α l`
(bottom, at the tail of `l`) and the last dart of the forward run (top). -/
theorem edgeInv_face_shape (hB : FSHyp M) {l : D} (hl : M.tail l)
    (hφ : M.tail (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l))) :
    ∃ a c, Shape M.toCombinatorialMap.faceSucc M.tail
        (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l)) a c ∧
      (M.toCombinatorialMap.faceSucc)^[a + c - 1]
        (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l)) =
          M.toCombinatorialMap.edgeInv l ∧
      dartHeadVertex M (M.toCombinatorialMap.edgeInv l) = dartTailVertex M l ∧
      changes M.toCombinatorialMap.faceSucc M.tail (M.toCombinatorialMap.edgeInv l) =
        {M.toCombinatorialMap.edgeInv l,
          (M.toCombinatorialMap.faceSucc)^[a - 1]
            (M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.edgeInv l))} := by
  classical
  set φ := M.toCombinatorialMap.faceSucc with hφdef
  set x := M.toCombinatorialMap.edgeInv l with hx
  obtain ⟨y, a, c, hy, hsh⟩ := face_shape hB x
  have hft : FT φ M.tail x := ⟨fun h => (tail_edgeInv hB.noMissing l).mp h hl, hφ⟩
  have hyx : φ x = y := hsh.ft_eq hy.symm hft
  rw [← hyx] at hsh
  have hlast : φ^[a + c - 1] (φ x) = x := by
    have h1 := iterate_sub_one_eq φ (φ x)
    have h2 := hsh.2.2.1
    rw [h2] at h1
    exact φ.injective h1
  refine ⟨a, c, hsh, hlast, head_edgeInv M l, ?_⟩
  -- the two extremal corners
  have hcard : (changes φ M.tail x).card = 2 := (card_changes hB).1 x
  have hxmem : x ∈ changes φ M.tail x :=
    mem_changes.mpr ⟨Equiv.Perm.SameCycle.refl _ _, ⟨fun h => absurd h hft.1, fun h => absurd hft.2 h⟩⟩
  have htop : φ^[a - 1] (φ x) ∈ changes φ M.tail x := by
    have hcyc : φ.SameCycle x (φ^[a - 1] (φ x)) :=
      Equiv.Perm.SameCycle.trans (⟨1, by simp⟩ : φ.SameCycle x (φ x)) (sameCycle_iterate φ _ _)
    refine mem_changes.mpr ⟨hcyc, ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · have := hsh.2.2.2.2 0 hsh.2.1
      rw [Nat.add_zero] at this
      rw [← Function.iterate_succ_apply' φ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsh.1]
      exact this
    · exact hsh.2.2.2.1 (a - 1) (by have := hsh.1; omega)
  have hne : x ≠ φ^[a - 1] (φ x) := by
    intro h
    have := hsh.2.2.2.1 (a - 1) (by have := hsh.1; omega)
    rw [← h] at this
    exact hft.1 this
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxmem
    · exact htop
  · rw [hcard, Finset.card_pair hne]

end FaceShape

end BipolarBusemann
