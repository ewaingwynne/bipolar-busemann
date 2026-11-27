module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQMiss

/-!
# `glue ∘ peel = id` in the case `missingize` (packet K5b, part 3)

`glue (missN M l) east` is isomorphic to `M`: `UR` of `missN M l` is nonempty, so the east step adds no dart
and makes `l` present again.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- If `glueN = 0` the glued dart type is `D`. -/
def glueEmptyEquiv (N : QMap D) (h : glueN N .east = 0) : GD N .east ≃ D where
  toFun := Sum.elim id (fun j => absurd j.2 (by omega))
  invFun := Sum.inl
  left_inv := fun x => by
    rcases x with x | j
    · rfl
    · exact absurd j.2 (by omega)
  right_inv := fun _ => rfl

@[simp] theorem glueEmptyEquiv_inl (N : QMap D) (h : glueN N .east = 0) (x : D) :
    glueEmptyEquiv N h (Sum.inl x) = x := rfl

@[simp] theorem glueEmptyEquiv_comp_inl (N : QMap D) (h : glueN N .east = 0) :
    (glueEmptyEquiv N h ∘ Sum.inl) = id := rfl

theorem map_glueEmptyEquiv_inl (N : QMap D) (h : glueN N .east = 0) (l : List D) :
    (l.map Sum.inl).map (glueEmptyEquiv N h) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left (fun x _ => rfl)

theorem miss_active (h : M.IsQ) {l : D} (hl : l ∈ M.UL) :
    ¬ M.miss l ∧ ¬ M.miss (M.B.toCombinatorialMap.edgeInv l) := by
  have hfl := h.fwd l (by simp [hl])
  have hbad : ∀ {x : D}, x ∈ M.UR ++ M.LL → M.B.toCombinatorialMap.edgeInv l = x → False := by
    intro x hx hxe
    have := h.fwd x (by simp at hx ⊢; tauto)
    rw [← hxe] at this
    exact (h.tail_edgeInv_iff l).mp this hfl
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  constructor
  · intro hm
    rcases (h.miss_iff l).mp hm with h1 | h1 | h1 | h1
    · exact (h.disj.2 l (by simp [h1])).1 hl
    · exact (h.disj.2 l (by simp [h1])).1 hl
    · exact hbad (x := M.B.toCombinatorialMap.edgeInv l) (by simp [h1]) rfl
    · exact hbad (x := M.B.toCombinatorialMap.edgeInv l) (by simp [h1]) rfl
  · intro hm
    rcases (h.miss_iff _).mp hm with h1 | h1 | h1 | h1
    · exact hbad (x := M.B.toCombinatorialMap.edgeInv l) (by simp [h1]) rfl
    · exact hbad (x := M.B.toCombinatorialMap.edgeInv l) (by simp [h1]) rfl
    · rw [hα] at h1
      exact (h.disj.2 l (by simp [h1])).1 hl
    · rw [hα] at h1
      exact (h.disj.2 l (by simp [h1])).1 hl

/-- `glue (missN M l) east ≅ M`. -/
noncomputable def glueMissIso (h : M.IsQ) {U : List D} {l : D} (hUL : M.UL = U ++ [l])
    (hN : ∀ d, ¬ (missN M l).B.missing d) :
    QIso (glue (missN M l) hN .east) M := by
  have hUR : (missN M l).UR ≠ [] := by simp [missN]
  have hn : glueN (missN M l) .east = 0 := glueN_east_a hUR
  have hmiss := miss_active h (l := l) (by simp [hUL])
  refine
    { e := glueEmptyEquiv (missN M l) hn
      edgeInv_comm := fun d => ?_
      phi_comm := fun d => ?_
      tail_iff := fun d => ?_
      miss_iff := fun d => ?_
      UL_eq := ?_
      UR_eq := ?_
      LR_eq := ?_
      LL_eq := ?_ }
  · rcases d with d | j
    · rfl
    · exact absurd j.2 (by omega)
  · rcases d with d | j
    · refine ((congrArg (glueEmptyEquiv (missN M l) hn)
        ((DFunLike.congr_fun (glueCM_faceSucc (missN M l) .east) (Sum.inl d)))).trans ?_)
      show (glueEmptyEquiv (missN M l) hn) (glueRho (missN M l) .east
        (Sum.inl (M.B.toCombinatorialMap.faceSucc d))) = _
      rw [glueRho_east_a hUR]; rfl
    · exact absurd j.2 (by omega)
  · rcases d with d | j
    · exact Iff.rfl
    · exact absurd j.2 (by omega)
  · rcases d with d | j
    · show M.miss d ↔ ((M.miss d ∨ d = l ∨ d = M.B.toCombinatorialMap.edgeInv l) ∧
        ¬ (some l = some d ∨ (some l).map M.B.toCombinatorialMap.edgeInv = some d))
      simp only [Option.some.injEq, Option.map_some]
      constructor
      · intro hm
        refine ⟨Or.inl hm, ?_⟩
        rintro (rfl | rfl)
        · exact hmiss.1 hm
        · exact hmiss.2 hm
      · rintro ⟨(hm | rfl | rfl), hn'⟩
        · exact hm
        · exact absurd (Or.inl rfl) hn'
        · exact absurd (Or.inr rfl) hn'
    · exact absurd j.2 (by omega)
  · show M.UL = (glueUL (missN M l) .east).map (glueEmptyEquiv (missN M l) hn)
    simp only [glueUL, newF_eq_nil_of_zero hn, List.take_nil, List.map_nil, List.append_nil, List.map_append,
      map_glueEmptyEquiv_inl]
    simp [missN, hUL]
  · show M.UR = (glueUR (missN M l) .east).map (glueEmptyEquiv (missN M l) hn)
    rw [glueUR, map_glueEmptyEquiv_inl]; simp [missN]
  · show M.LR = (glueLR (missN M l) .east).map (glueEmptyEquiv (missN M l) hn)
    simp only [glueLR, newF_eq_nil_of_zero hn, List.take_nil, List.map_nil, List.append_nil]
    rw [map_glueEmptyEquiv_inl]; rfl
  · show M.LL = (glueLL (missN M l) .east).map (glueEmptyEquiv (missN M l) hn)
    rw [glueLL, map_glueEmptyEquiv_inl]; rfl

end QMap

end BipolarBusemann

end
