/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound
public import BipolarBusemann.Internal.CutGlue.RestrictLemmas
public import BipolarBusemann.Internal.CutGlue.SeamOuter

/-!
# The glue of two maps along a seam (packet CG7, part 15): dart count and connectedness

The glue has `NA + NB - 2h` darts, and it is connected as soon as `A` and `B` are.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-- The glue darts as a sum of the darts of `A` and `B` off the seam boundary. -/
def dartEquiv : C.Dart ≃ {a : Fin NA // ¬ C.hasA a} ⊕ {b : Fin NB // ¬ C.hasB b} where
  toFun x := match x with
    | ⟨Sum.inl a, hx⟩ => Sum.inl ⟨a, C.not_hasA_of_valid hx⟩
    | ⟨Sum.inr b, hx⟩ => Sum.inr ⟨b, C.not_hasB_of_valid hx⟩
  invFun x := match x with
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, C.inl_valid ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, C.inr_valid hb⟩
  left_inv := by rintro ⟨x | x, hx⟩ <;> rfl
  right_inv := by rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> rfl

theorem ncard_hasA : {a : Fin NA | C.hasA a}.ncard = C.h := by
  have : {a : Fin NA | C.hasA a} = (fun k : Fin C.h => C.aL k) '' Set.univ := by
    ext a
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, trivial, rfl⟩
    · rintro ⟨k, -, rfl⟩; exact ⟨k, k.2, rfl⟩
  rw [this, Set.ncard_image_of_injective _ (fun i j h => Fin.ext (C.aL_inj i.2 j.2 h))]
  simp

theorem ncard_hasB : {b : Fin NB | C.hasB b}.ncard = C.h := by
  have : {b : Fin NB | C.hasB b} = (fun k : Fin C.h => C.bU k) '' Set.univ := by
    ext a
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, trivial, rfl⟩
    · rintro ⟨k, -, rfl⟩; exact ⟨k, k.2, rfl⟩
  rw [this, Set.ncard_image_of_injective _ (fun i j h => Fin.ext (C.bU_inj i.2 j.2 h))]
  simp

theorem card_dart : Fintype.card C.Dart + 2 * C.h = NA + NB := by
  have h1 := Set.ncard_add_ncard_compl {a : Fin NA | C.hasA a}
  have h2 := Set.ncard_add_ncard_compl {b : Fin NB | C.hasB b}
  rw [C.ncard_hasA, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [C.ncard_hasB, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have h3 : Fintype.card C.Dart = {a : Fin NA | C.hasA a}ᶜ.ncard + {b : Fin NB | C.hasB b}ᶜ.ncard := by
    rw [Fintype.card_congr C.dartEquiv, Fintype.card_sum]
    congr 1
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  omega

theorem numEdges_glue : 2 * C.glueMap.toCombinatorialMap.numEdges = Fintype.card C.Dart :=
  C.glueMap.toCombinatorialMap.two_mul_numEdges

/-! ### Connectedness -/

/-- The connectivity step relation of a combinatorial map. -/
abbrev Step (M : CombinatorialMap C.Dart) (x y : C.Dart) : Prop :=
  y = M.rot x ∨ y = M.rot.symm x ∨ y = M.edgeInv x ∨ y = M.edgeInv.symm x

theorem conn_pow (n : ℕ) (x : C.Dart) :
    ReflTransGen (Step C C.glueMap.toCombinatorialMap) x ((C.rotP ^ n) x) := by
  induction n generalizing x with
  | zero => exact ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact ReflTransGen.head (Or.inl rfl) (ih (C.rotP x))

theorem conn_of_sameCycle {x y : C.Dart} (h : C.rotP.SameCycle x y) :
    ReflTransGen (Step C C.glueMap.toCombinatorialMap) x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact C.conn_pow n x

theorem alphaP_symm (x : C.Dart) : C.alphaP.symm x = C.alphaP x := by
  rw [Equiv.symm_apply_eq, C.alphaP_alphaP]

theorem conn_iA {a a' : Fin NA}
    (h : ReflTransGen (fun x y : Fin NA => y = A.toCombinatorialMap.rot x ∨
      y = A.toCombinatorialMap.rot.symm x ∨ y = A.toCombinatorialMap.edgeInv x ∨
      y = A.toCombinatorialMap.edgeInv.symm x) a a') :
    ReflTransGen (Step C C.glueMap.toCombinatorialMap) (C.iA a) (C.iA a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c _ hs ih =>
    refine ih.trans ?_
    rcases hs with rfl | rfl | rfl | rfl
    · exact C.conn_of_sameCycle ((C.sameCycle_iA_iff _ _).mpr
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
    · refine C.conn_of_sameCycle ((C.sameCycle_iA_iff _ _).mpr ?_)
      have := (Equiv.Perm.sameCycle_apply_right (f := C.sA) (x := C.sA.symm b)
        (y := C.sA.symm b)).mpr (Equiv.Perm.SameCycle.refl _ _)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · exact ReflTransGen.single (Or.inr (Or.inr (Or.inl (C.alphaP_iA _).symm)))
    · refine ReflTransGen.single (Or.inr (Or.inr (Or.inr ?_)))
      change C.iA (A.toCombinatorialMap.edgeInv.symm b) = C.alphaP.symm (C.iA b)
      rw [C.alphaP_symm, C.alphaP_iA]
      congr 1
      rw [Equiv.symm_apply_eq]; exact (A.toCombinatorialMap.edgeInv_invol _).symm

theorem conn_iB {b b' : Fin NB}
    (h : ReflTransGen (fun x y : Fin NB => y = B.toCombinatorialMap.rot x ∨
      y = B.toCombinatorialMap.rot.symm x ∨ y = B.toCombinatorialMap.edgeInv x ∨
      y = B.toCombinatorialMap.edgeInv.symm x) b b') :
    ReflTransGen (Step C C.glueMap.toCombinatorialMap) (C.iB b) (C.iB b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b' c _ hs ih =>
    refine ih.trans ?_
    rcases hs with rfl | rfl | rfl | rfl
    · exact C.conn_of_sameCycle ((C.sameCycle_iB_iff _ _).mpr
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
    · refine C.conn_of_sameCycle ((C.sameCycle_iB_iff _ _).mpr ?_)
      have := (Equiv.Perm.sameCycle_apply_right (f := C.sB) (x := C.sB.symm b')
        (y := C.sB.symm b')).mpr (Equiv.Perm.SameCycle.refl _ _)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · exact ReflTransGen.single (Or.inr (Or.inr (Or.inl (C.alphaP_iB _).symm)))
    · refine ReflTransGen.single (Or.inr (Or.inr (Or.inr ?_)))
      change C.iB (B.toCombinatorialMap.edgeInv.symm b') = C.alphaP.symm (C.iB b')
      rw [C.alphaP_symm, C.alphaP_iB]
      congr 1
      rw [Equiv.symm_apply_eq]; exact (B.toCombinatorialMap.edgeInv_invol _).symm

theorem isConnected_glue : C.glueMap.toCombinatorialMap.IsConnected := by
  have hA := C.plA.1
  have hB := C.plB.1
  have key : ∀ x y : C.Dart,
      ReflTransGen (Step C C.glueMap.toCombinatorialMap) x y := by
    -- everything is connected to the seam dart `iA (aL 0)`
    have hx0 : ∀ x : C.Dart, ReflTransGen (Step C C.glueMap.toCombinatorialMap) x
        (C.iA (C.aL 0)) := by
      intro x
      rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact C.conn_iA (hA a (C.aL 0))
      · have h1 := C.conn_iB (hB b (C.gB (C.bU (C.h - 1))))
        rw [C.iB_gB_bU (by have := C.h_pos; omega)] at h1
        simpa using h1
    intro x y
    exact (hx0 x).trans (by
      -- symmetric: `iA (aL 0)` to `y`
      rcases C.dart_cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact C.conn_iA (hA (C.aL 0) a)
      · have h1 := C.conn_iB (hB (C.gB (C.bU (C.h - 1))) b)
        rw [C.iB_gB_bU (by have := C.h_pos; omega)] at h1
        simpa using h1)
  exact key

end SeamCfg

end CutGlue

end BipolarBusemann

end
