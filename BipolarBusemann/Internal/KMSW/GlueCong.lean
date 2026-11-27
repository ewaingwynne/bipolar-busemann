module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Glue
public import BipolarBusemann.Internal.KMSW.GlueIsoQ
public import BipolarBusemann.Internal.KMSW.GluePhi

/-!
# `glue` is compatible with `QIso` (packet K4b, deliverable 3)

`glue_congr`: a `QIso M N` induces a `QIso (glue M hM t) (glue N hN t)`, and admissibility of a step is
invariant under `QIso`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

/-- `formPerm` commutes with bijections. -/
theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    ∀ (l : List α) (x : α), (l.map f).formPerm (f x) = f (l.formPerm x)
  | [], x => by simp
  | [a], x => by simp
  | a :: b :: l, x => by
    have ih := formPerm_map_apply f (b :: l) x
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [← List.map_cons] at *
    rw [ih]
    exact f.injective.swap_apply a b _

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem glueN_eq {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) : glueN N t = glueN M t := by
  cases t with
  | east =>
    by_cases hU : M.UR = []
    · simp [glueN, hU, I.UR_eq_nil.mpr hU]
    · have : ¬ N.UR = [] := fun h => hU (I.UR_eq_nil.mp h)
      simp [glueN, hU, this]
  | face x y => rfl

theorem Adm_iff {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) : N.Adm t ↔ M.Adm t := by
  cases t with
  | east => exact Iff.rfl
  | face x y => simp only [Adm]; rw [I.length_UL]

/-- The bijection of dart types of `glue M t` and `glue N t`. -/
def glueEquiv {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) : GD M t ≃ GD N t :=
  Equiv.sumCongr I.e (finCongr (by rw [glueN_eq I t]))

theorem glueEquiv_inl {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) (d : D) :
    glueEquiv I t (Sum.inl d) = Sum.inl (I.e d) := rfl

theorem glueEquiv_inr_val {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step)
    (j : Fin (2 * glueN M t)) :
    ∃ j' : Fin (2 * glueN N t), glueEquiv I t (Sum.inr j) = Sum.inr j' ∧ j'.1 = j.1 :=
  ⟨_, rfl, rfl⟩

theorem newF_map_cast {a b : ℕ} (h : a = b) :
    (newF a).map (finCongr (by rw [h]) : Fin (2 * a) ≃ Fin (2 * b)) = newF b := by
  subst h; simp

theorem newB_map_cast {a b : ℕ} (h : a = b) :
    (newB a).map (finCongr (by rw [h]) : Fin (2 * a) ≃ Fin (2 * b)) = newB b := by
  subst h; simp

theorem glueEquiv_map_newF {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) :
    ((newF (glueN M t)).map (Sum.inr : Fin (2 * glueN M t) → GD M t)).map (glueEquiv I t) =
      (newF (glueN N t)).map (Sum.inr : Fin (2 * glueN N t) → GD N t) := by
  rw [List.map_map]
  have := newF_map_cast (a := glueN M t) (b := glueN N t) (glueN_eq I t).symm
  rw [← this, List.map_map]
  rfl

theorem glueEquiv_map_newB {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) :
    ((newB (glueN M t)).map (Sum.inr : Fin (2 * glueN M t) → GD M t)).map (glueEquiv I t) =
      (newB (glueN N t)).map (Sum.inr : Fin (2 * glueN N t) → GD N t) := by
  rw [List.map_map]
  have := newB_map_cast (a := glueN M t) (b := glueN N t) (glueN_eq I t).symm
  rw [← this, List.map_map]
  rfl

theorem glueRho_map {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) (z : GD M t) :
    glueEquiv I t (glueRho M t z) = glueRho N t (glueEquiv I t z) := by
  have hUL : N.UL = M.UL.map I.e := I.UL_eq
  cases t with
  | east =>
    have hlast : N.UL.getLast? = M.UL.getLast?.map I.e := by rw [hUL, List.getLast?_map]
    cases hM : M.UL.getLast? with
    | none =>
      have hN : N.UL.getLast? = none := by rw [hlast, hM]; rfl
      simp only [glueRho, hM, hN]; rfl
    | some a =>
      have hN : N.UL.getLast? = some (I.e a) := by rw [hlast, hM]; rfl
      by_cases hU : M.UR = []
      · have hU' : N.UR = [] := I.UR_eq_nil.mpr hU
        rw [glueRho_east_b hM hU, glueRho_east_b hN hU']
        have hl : ([Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++
            (newF (glueN M .east)).map Sum.inr ++ (newB (glueN M .east)).map Sum.inr :
              List (GD M .east)).map (glueEquiv I .east) =
            [Sum.inl (N.B.toCombinatorialMap.faceSucc (I.e a))] ++
            (newF (glueN N .east)).map Sum.inr ++ (newB (glueN N .east)).map Sum.inr := by
          rw [List.map_append, List.map_append, glueEquiv_map_newF, glueEquiv_map_newB]
          simp only [List.map_cons, List.map_nil, glueEquiv_inl, I.phi_comm]
        rw [← hl]
        exact (formPerm_map_apply (glueEquiv I .east) _ z).symm
      · have hU' : ¬ N.UR = [] := fun h => hU (I.UR_eq_nil.mp h)
        rw [glueRho_east_a hU, glueRho_east_a hU']; rfl
  | face x y =>
    have hlast : N.UL.getLast? = M.UL.getLast?.map I.e := by rw [hUL, List.getLast?_map]
    have hdrop : (N.UL.drop (N.UL.length - (x + 1))).head? =
        (M.UL.drop (M.UL.length - (x + 1))).head?.map I.e := by
      rw [hUL, List.length_map, ← List.map_drop, List.head?_map]
    cases hM : M.UL.getLast? with
    | none =>
      have hN : N.UL.getLast? = none := by rw [hlast, hM]; rfl
      simp only [glueRho, hM, hN]; rfl
    | some a =>
      have hN : N.UL.getLast? = some (I.e a) := by rw [hlast, hM]; rfl
      cases hc : (M.UL.drop (M.UL.length - (x + 1))).head? with
      | none =>
        have hc' : (N.UL.drop (N.UL.length - (x + 1))).head? = none := by rw [hdrop, hc]; rfl
        simp only [glueRho, hM, hN, hc, hc']; rfl
      | some c =>
        have hc' : (N.UL.drop (N.UL.length - (x + 1))).head? = some (I.e c) := by
          rw [hdrop, hc]; rfl
        rw [glueRho_face hM hc, glueRho_face hN hc']
        have hl : ([Sum.inl c] ++ (newF (glueN M (.face x y))).map Sum.inr ++
            [Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++
            (newB (glueN M (.face x y))).map Sum.inr : List (GD M (.face x y))).map
              (glueEquiv I (.face x y)) =
            [Sum.inl (I.e c)] ++ (newF (glueN N (.face x y))).map Sum.inr ++
            [Sum.inl (N.B.toCombinatorialMap.faceSucc (I.e a))] ++
            (newB (glueN N (.face x y))).map Sum.inr := by
          rw [List.map_append, List.map_append, List.map_append, glueEquiv_map_newF,
            glueEquiv_map_newB]
          simp only [List.map_cons, List.map_nil, glueEquiv_inl, I.phi_comm]
        rw [← hl]
        exact (formPerm_map_apply (glueEquiv I (.face x y)) _ z).symm

theorem map_inl_glueEquiv {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) (l : List D) :
    (l.map (Sum.inl : D → GD M t)).map (glueEquiv I t) = (l.map I.e).map (Sum.inl : E → GD N t) := by
  rw [List.map_map, List.map_map]; rfl

theorem take_newF_glueEquiv {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) (k : ℕ) :
    (((newF (glueN M t)).take k).map (Sum.inr : Fin (2 * glueN M t) → GD M t)).map
        (glueEquiv I t) =
      ((newF (glueN N t)).take k).map (Sum.inr : Fin (2 * glueN N t) → GD N t) := by
  have h := congrArg (List.take k) (glueEquiv_map_newF I t)
  simpa only [← List.map_take] using h

theorem drop_newF_glueEquiv {M : QMap D} {N : QMap E} (I : QIso M N) (t : Step) (k : ℕ) :
    (((newF (glueN M t)).drop k).map (Sum.inr : Fin (2 * glueN M t) → GD M t)).map
        (glueEquiv I t) =
      ((newF (glueN N t)).drop k).map (Sum.inr : Fin (2 * glueN N t) → GD N t) := by
  have h := congrArg (List.drop k) (glueEquiv_map_newF I t)
  simpa only [← List.map_drop] using h

/-- `glue` is compatible with `QIso` (deliverable 3). -/
noncomputable def glueQIso {M : QMap D} {N : QMap E} (I : QIso M N) (hM : ∀ d, ¬ M.B.missing d)
    (hN : ∀ d, ¬ N.B.missing d) (t : Step) : QIso (glue M hM t) (glue N hN t) where
  e := glueEquiv I t
  edgeInv_comm := by
    intro d
    rcases d with d | j
    · exact congrArg Sum.inl (I.edgeInv_comm d)
    · exact congrArg Sum.inr (Fin.ext (by simp [KState.alphaPerm_val]))
  phi_comm := by
    intro d
    show glueEquiv I t ((glueCM M t).faceSucc d) = (glueCM N t).faceSucc (glueEquiv I t d)
    rw [glueCM_faceSucc, glueCM_faceSucc]
    show glueEquiv I t (glueRho M t (Equiv.sumCongr M.B.toCombinatorialMap.faceSucc
        (Equiv.refl _) d)) =
      glueRho N t (Equiv.sumCongr N.B.toCombinatorialMap.faceSucc (Equiv.refl _) (glueEquiv I t d))
    rw [glueRho_map]
    congr 1
    rcases d with d | j
    · exact congrArg Sum.inl (I.phi_comm d)
    · rfl
  tail_iff := by
    intro d
    rcases d with d | j
    · exact I.tail_iff d
    · exact Iff.rfl
  miss_iff := by
    intro d
    show glueMiss N t (glueEquiv I t d) ↔ glueMiss M t d
    cases t with
    | east =>
      rcases d with d | j
      · simp only [glueMiss, glueEquiv_inl, Sum.elim_inl, I.miss_iff, I.UR_eq, List.head?_map]
        have e1 : (Option.map I.e M.UR.head? = some (I.e d)) ↔ (M.UR.head? = some d) := by
          cases M.UR.head? <;> simp [I.e.injective.eq_iff]
        have e2 : (Option.map N.B.toCombinatorialMap.edgeInv (Option.map I.e M.UR.head?) =
            some (I.e d)) ↔ (Option.map M.B.toCombinatorialMap.edgeInv M.UR.head? = some d) := by
          rw [Option.map_map]
          have : N.B.toCombinatorialMap.edgeInv ∘ I.e = I.e ∘ M.B.toCombinatorialMap.edgeInv := by
            funext z; simp [I.edgeInv_comm]
          rw [this, ← Option.map_map]
          cases M.UR.head?.map M.B.toCombinatorialMap.edgeInv <;> simp [I.e.injective.eq_iff]
        rw [e1, e2]
      · rfl
    | face x y =>
      rcases d with d | j
      · exact I.miss_iff d
      · exact Iff.rfl
  UL_eq := by
    show glueUL N t = (glueUL M t).map (glueEquiv I t)
    cases t with
    | east =>
      simp only [glueUL, List.map_append, map_inl_glueEquiv, I.UL_eq, I.UR_eq, List.map_take]
      rw [glueEquiv_map_newF I .east]
    | face x y =>
      simp only [glueUL, List.map_append, map_inl_glueEquiv, I.UL_eq, List.length_map,
        List.map_take]
      rw [glueEquiv_map_newF I (.face x y)]
  UR_eq := by
    show glueUR N t = (glueUR M t).map (glueEquiv I t)
    cases t with
    | east =>
      simp only [glueUR, map_inl_glueEquiv, I.UR_eq, List.map_drop]
    | face x y =>
      simp only [glueUR, List.map_append, map_inl_glueEquiv, I.UR_eq]
      rw [drop_newF_glueEquiv I (.face x y) 1]
  LR_eq := by
    show glueLR N t = (glueLR M t).map (glueEquiv I t)
    cases t with
    | east =>
      simp only [glueLR, List.map_append, map_inl_glueEquiv, I.LR_eq]
      rw [take_newF_glueEquiv I .east 1]
    | face x y =>
      simp only [glueLR, map_inl_glueEquiv, I.LR_eq]
  LL_eq := by
    show glueLL N t = (glueLL M t).map (glueEquiv I t)
    simp only [glueLL, map_inl_glueEquiv, I.LL_eq]

end QMap

end BipolarBusemann

end
