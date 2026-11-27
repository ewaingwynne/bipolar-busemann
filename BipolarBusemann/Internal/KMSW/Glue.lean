module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.KMap

/-!
# One forward step as surgery on a marked map: `glue` (packet K4b, deliverable 2)

`QMap.glue M hM t` is Definition 2.3, the one-sided cases (1)(a), (1)(b), (2)(a) with `m = 0`, as a
construction on the marked map `M`, on the dart type `D ⊕ Fin (2 * glueN M t)` (the new edges have the darts
`inr ⟨2 i, _⟩` (forward) and `inr ⟨2 i + 1, _⟩` (backward), `i < glueN M t`):

* `east`, `UR = u :: _` (case (1)(a)): no new edge, `u` becomes present: `UL := UL ++ [u]`, `UR := UR.tail`;
* `east`, `UR = []` (case (1)(b)): one new edge (a pendant edge at the top) appended to `UL` and `LR`;
* `face x y`, `x + 1 ≤ |UL|` (case (2)(a)): `y + 1` new edges; edge `0` is the new active edge, the edges
  `1..y` are new missing edges, prepended to `UR`; the face has right run the last `x + 1` edges of `UL`.

The face permutation is `ρ ∘ (φ ⊕ id)` where `ρ` is one explicit cycle (`List.formPerm`) through the darts
where the old face cycle is cut, and the new darts.  `glue` needs `hM : ∀ d, ¬ M.B.missing d` (the completed
map of a marked map is a map without missing edges: this is the orientation `tail_iff` of `B`); this is the
only hypothesis and is part of `IsStd`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace QMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The step `t` is admissible for the marked map `M`: every east step, and a face step `(-x, y)` with
`x + 1 ≤ |UL|` (case (2)(a) of Definition 2.3, no new missing lower-left edges). -/
def Adm (M : QMap D) : Step → Prop
  | .east => True
  | .face x _ => x + 1 ≤ M.UL.length

/-- The number of new edges of `glue M t`. -/
def glueN (M : QMap D) : Step → ℕ
  | .east => if M.UR = [] then 1 else 0
  | .face _ y => y + 1

/-- The dart type of `glue M t`. -/
abbrev GD (M : QMap D) (t : Step) : Type _ := D ⊕ Fin (2 * glueN M t)

/-- The forward darts `0, 2, 4, …` of `n` new edges, in order. -/
def newF (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange n).map fun i => ⟨2 * i.1, by have := i.2; omega⟩

/-- The backward darts of `n` new edges, in the order `2n - 1, …, 3, 1`. -/
def newB (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange n).reverse.map fun i => ⟨2 * i.1 + 1, by have := i.2; omega⟩

theorem alphaPerm_ne (n : ℕ) (d : Fin (2 * n)) : KState.alphaPerm n d ≠ d := by
  intro hd
  have := congrArg Fin.val hd
  simp only [KState.alphaPerm_val] at this
  rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
  · rw [hk, KState.xor1_even] at this; omega
  · rw [hk, KState.xor1_odd] at this; omega

/-- The cycle `ρ` through the cut points and the new darts (see the module docstring). -/
noncomputable def glueRho (M : QMap D) (t : Step) : Equiv.Perm (GD M t) :=
  match t with
  | .east =>
    match M.UL.getLast? with
    | some a =>
      if M.UR = [] then
        List.formPerm ([Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++
          (newF (glueN M .east)).map Sum.inr ++ (newB (glueN M .east)).map Sum.inr)
      else 1
    | none => 1
  | .face x y =>
    match M.UL.getLast?, (M.UL.drop (M.UL.length - (x + 1))).head? with
    | some a, some c =>
      List.formPerm ([Sum.inl c] ++ (newF (glueN M (.face x y))).map Sum.inr ++
        [Sum.inl (M.B.toCombinatorialMap.faceSucc a)] ++ (newB (glueN M (.face x y))).map Sum.inr)
    | _, _ => 1

/-- The face permutation of `glue M t`. -/
noncomputable def gluePhi (M : QMap D) (t : Step) : Equiv.Perm (GD M t) :=
  glueRho M t * Equiv.sumCongr M.B.toCombinatorialMap.faceSucc (Equiv.refl _)

/-- The edge involution of `glue M t`. -/
def glueAlpha (M : QMap D) (t : Step) : Equiv.Perm (GD M t) :=
  Equiv.sumCongr M.B.toCombinatorialMap.edgeInv (KState.alphaPerm (glueN M t))

/-- The combinatorial map of `glue M t`. -/
noncomputable def glueCM (M : QMap D) (t : Step) : CombinatorialMap (GD M t) where
  edgeInv := glueAlpha M t
  edgeInv_invol := fun d => by
    rcases d with d | d
    · simp [glueAlpha, M.B.toCombinatorialMap.edgeInv_invol]
    · apply congrArg Sum.inr
      apply Fin.ext
      simp
  edgeInv_ne := fun d hd => by
    rcases d with d | d
    · simp only [glueAlpha, Equiv.sumCongr_apply, Sum.map_inl] at hd
      exact M.B.toCombinatorialMap.edgeInv_ne d (Sum.inl_injective hd)
    · simp only [glueAlpha, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hd
      exact alphaPerm_ne _ d hd
  rot := glueAlpha M t * (gluePhi M t)⁻¹

theorem glueCM_faceSucc (M : QMap D) (t : Step) : (glueCM M t).faceSucc = gluePhi M t := by
  unfold CombinatorialMap.faceSucc
  show (glueAlpha M t * (gluePhi M t)⁻¹)⁻¹ * glueAlpha M t = _
  have : glueAlpha M t * glueAlpha M t = 1 := by
    ext d
    rcases d with d | d
    · simp [glueAlpha, M.B.toCombinatorialMap.edgeInv_invol]
    · simp [glueAlpha, KState.alphaPerm_mul_self]
  have h2 : (glueAlpha M t)⁻¹ = glueAlpha M t := inv_eq_of_mul_eq_one_right this
  simp [mul_inv_rev, h2, mul_assoc, this]

/-- The orientation of `glue M t`: the old one on old darts, the even darts of the new edges. -/
def glueTail (M : QMap D) (t : Step) : GD M t → Prop :=
  Sum.elim M.B.tail (fun j => j.1 % 2 = 0)

/-- The set of KMSW-missing darts of `glue M t`. -/
def glueMiss (M : QMap D) (t : Step) : GD M t → Prop :=
  match t with
  | .east => Sum.elim (fun d => M.miss d ∧ ¬ (M.UR.head? = some d ∨
      M.UR.head?.map M.B.toCombinatorialMap.edgeInv = some d)) (fun _ => False)
  | .face _ _ => Sum.elim M.miss (fun j => 2 ≤ j.1)

/-- The upper-left list of `glue M t`. -/
def glueUL (M : QMap D) (t : Step) : List (GD M t) :=
  match t with
  | .east => M.UL.map Sum.inl ++ ((M.UR.take 1).map Sum.inl ++
      ((newF (glueN M .east)).take 1).map Sum.inr)
  | .face x y => (M.UL.take (M.UL.length - (x + 1))).map Sum.inl ++
      ((newF (glueN M (.face x y))).take 1).map Sum.inr

/-- The upper-right list of `glue M t`. -/
def glueUR (M : QMap D) (t : Step) : List (GD M t) :=
  match t with
  | .east => (M.UR.drop 1).map Sum.inl
  | .face x y => ((newF (glueN M (.face x y))).drop 1).map Sum.inr ++ M.UR.map Sum.inl

/-- The lower-right list of `glue M t`. -/
def glueLR (M : QMap D) (t : Step) : List (GD M t) :=
  match t with
  | .east => M.LR.map Sum.inl ++ ((newF (glueN M .east)).take 1).map Sum.inr
  | .face _ _ => M.LR.map Sum.inl

/-- The lower-left list of `glue M t`. -/
def glueLL (M : QMap D) (t : Step) : List (GD M t) := M.LL.map Sum.inl

/-- The completed map of `glue M t`. -/
noncomputable def glueB (M : QMap D) (hM : ∀ d, ¬ M.B.missing d) (t : Step) :
    DirectedMapWithMissing (GD M t) where
  toCombinatorialMap := glueCM M t
  missing := fun _ => False
  missing_edgeInv := fun _ => Iff.rfl
  tail := glueTail M t
  tail_iff := fun d _ => by
    rcases d with d | d
    · exact M.B.tail_iff d (hM d)
    · show d.1 % 2 = 0 ↔ ¬ ((KState.alphaPerm _ d).1 % 2 = 0)
      rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
      · simp only [KState.alphaPerm_val, hk, KState.xor1_even]; omega
      · simp only [KState.alphaPerm_val, hk, KState.xor1_odd]; omega
  tail_missing := fun _ hd => hd.elim
  outer := (glueUL M t).headD (Sum.inl M.B.outer)
  missing_outer := fun _ hd => hd.elim

/-- The marked map `glue M t` (Definition 2.3, one-sided cases). -/
noncomputable def glue (M : QMap D) (hM : ∀ d, ¬ M.B.missing d) (t : Step) : QMap (GD M t) where
  B := glueB M hM t
  miss := glueMiss M t
  UL := glueUL M t
  UR := glueUR M t
  LR := glueLR M t
  LL := glueLL M t

end QMap

end BipolarBusemann

end
