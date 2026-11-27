/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamCross

/-!
# The glue of two maps along a seam (packet CG7, part 11): the vertices of the glue

The vertices of `A` and of `B` embed into the vertices of the glue (`fV`, `gV`), every vertex of the
glue is in the image of one of them, and `fV u = gV w` iff `u` and `w` are the `i`-th seam vertices
of `A` and `B` (`vertex_cross`).  Every directed step of the glue comes from a step of `A` or of `B`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-- The embedding of the vertices of `A` into the vertices of the glue. -/
def fV : MapVertex A → MapVertex C.glueMap :=
  Quotient.lift (fun a => dartTailVertex C.glueMap (C.iA a)) (fun a b h =>
    Quotient.sound ((C.sameCycle_iA_iff a b).mpr h))

/-- The embedding of the vertices of `B` into the vertices of the glue. -/
def gV : MapVertex B → MapVertex C.glueMap :=
  Quotient.lift (fun b => dartTailVertex C.glueMap (C.iB b)) (fun a b h =>
    Quotient.sound ((C.sameCycle_iB_iff a b).mpr h))

theorem fV_tail (a : Fin NA) : C.fV (dartTailVertex A a) = dartTailVertex C.glueMap (C.iA a) := rfl

theorem gV_tail (b : Fin NB) : C.gV (dartTailVertex B b) = dartTailVertex C.glueMap (C.iB b) := rfl

theorem fV_injective : Function.Injective C.fV := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ a =>
  induction v using Quotient.inductionOn with
  | _ b =>
  exact Quotient.sound ((C.sameCycle_iA_iff a b).mp (Quotient.exact h))

theorem gV_injective : Function.Injective C.gV := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ a =>
  induction v using Quotient.inductionOn with
  | _ b =>
  exact Quotient.sound ((C.sameCycle_iB_iff a b).mp (Quotient.exact h))

theorem vertex_cover (v : MapVertex C.glueMap) : (∃ u, C.fV u = v) ∨ ∃ w, C.gV w = v := by
  induction v using Quotient.inductionOn with
  | _ x =>
  rcases C.dart_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨dartTailVertex A a, rfl⟩
  · exact Or.inr ⟨dartTailVertex B b, rfl⟩

theorem sameCycle_seam {i : ℕ} (hi : i ≤ C.h) :
    C.rotP.SameCycle (C.iA (C.aL (C.h - i))) (C.iB (C.bU i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have h1 := (C.sameCycle_iA_iff (C.aL (C.h - 0)) (C.sA (C.aL (C.h - 0)))).mpr
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
    rw [C.iA_gA_aL (by have := C.h_pos; omega) (by omega)] at h1
    rw [Nat.sub_zero, Nat.sub_self] at h1
    exact h1
  · have hk : C.h - i < C.h := by omega
    rw [C.iA_aL hk]
    refine (C.sameCycle_iB_iff _ _).mpr ?_
    have e : C.h - 1 - (C.h - i) = i - 1 := by omega
    rw [e]
    have := C.sameCycle_gB_bU (i - 1)
    rwa [Nat.sub_add_cancel hi1] at this

theorem fV_seam {i : ℕ} (hi : i ≤ C.h) : C.fV (C.vA i) = C.gV (C.vB i) :=
  Quotient.sound (C.sameCycle_seam hi)

theorem vertex_cross {u : MapVertex A} {w : MapVertex B} (h : C.fV u = C.gV w) :
    ∃ i ≤ C.h, u = C.vA i ∧ w = C.vB i := by
  induction u using Quotient.inductionOn with
  | _ a =>
  induction w using Quotient.inductionOn with
  | _ b =>
  obtain ⟨k, hk, hc⟩ := C.cross (Quotient.exact h)
  refine ⟨C.h - k, by omega, ?_, ?_⟩
  · unfold vA
    rw [Nat.sub_sub_self hk]
    exact Quotient.sound ((C.sameCycle_iA_iff _ _).mp hc)
  · have h2 : C.rotP.SameCycle (C.iB b) (C.iB (C.bU (C.h - k))) :=
      (Quotient.exact h).symm.trans (hc.trans (C.sameCycle_seam (by omega : C.h - k ≤ C.h)
        |> fun h3 => by rwa [Nat.sub_sub_self hk] at h3))
    exact Quotient.sound ((C.sameCycle_iB_iff _ _).mp h2)

theorem tailD_iA (a : Fin NA) : C.tailD (C.iA a) ↔ A.tail a := by
  by_cases ha : C.hasA a
  · obtain ⟨k, hk, rfl⟩ := ha
    rw [C.iA_aL hk, C.iB_of_not (C.not_hasB_gB_bU (by omega))]
    exact ⟨fun h => absurd h (C.not_tail_gB_bU (by omega)), fun h => absurd h (C.not_tail_aL hk)⟩
  · rw [C.iA_of_not ha]; exact Iff.rfl

theorem tailD_iB (b : Fin NB) : C.tailD (C.iB b) ↔ B.tail b := by
  by_cases hb : C.hasB b
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [C.iB_bU hi, C.iA_of_not (C.not_hasA_gA_aL (by omega))]
    exact ⟨fun _ => C.tail_bU hi, fun _ => C.tail_gA_aL (by omega)⟩
  · rw [C.iB_of_not hb]; exact Iff.rfl

theorem step_cases {u v : MapVertex C.glueMap} (h : C.glueMap.directedStep u v) :
    (∃ x y, A.directedStep x y ∧ C.fV x = u ∧ C.fV y = v) ∨
    (∃ x y, B.directedStep x y ∧ C.gV x = u ∧ C.gV y = v) := by
  obtain ⟨d, -, ht, hu, hv⟩ := h
  rcases C.dart_cases d with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · left
    have hta : A.tail a := (C.tailD_iA a).mp ht
    refine ⟨dartTailVertex A a, dartTailVertex A (C.gA a), ⟨a, C.nmA a, hta, rfl, rfl⟩, hu, ?_⟩
    rw [← hv]
    change dartTailVertex C.glueMap (C.iA (C.gA a)) = Quotient.mk _ (C.glueMap.edgeInv (C.iA a))
    rw [← C.alphaP_iA]; rfl
  · right
    have htb : B.tail b := (C.tailD_iB b).mp ht
    refine ⟨dartTailVertex B b, dartTailVertex B (C.gB b), ⟨b, C.nmB b, htb, rfl, rfl⟩, hu, ?_⟩
    rw [← hv]
    change dartTailVertex C.glueMap (C.iB (C.gB b)) = Quotient.mk _ (C.glueMap.edgeInv (C.iB b))
    rw [← C.alphaP_iB]; rfl

end SeamCfg

end CutGlue

end BipolarBusemann

end
