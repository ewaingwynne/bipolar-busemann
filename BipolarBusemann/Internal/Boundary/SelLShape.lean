module

public import Mathlib
public import BipolarBusemann.Internal.Maps.FaceShape
public import BipolarBusemann.Internal.KMSW.QIsQMain
public import BipolarBusemann.Internal.LocalLimit.PropsInOut

/-!
# Lemma 2.13, boundaries: the left selector (KL), the corner at a vertex of `UL` (packet IN3)

Around a non-pole vertex of a bipolar map there are exactly two switch corners (`FaceShape.card_changes`).
Hence two in-darts whose right neighbours are out-darts coincide (`two_ft_eq`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace FaceShape

open CycleChanges

theorem two_ft_eq {D : Type*} [Fintype D] [DecidableEq D] {M : DirectedMapWithMissing D}
    (hB : FSHyp M) {x1 x2 p : D} (hs : ¬ IsSrc M (dartTailVertex M x1))
    (hk : ¬ IsSnk M (dartTailVertex M x1))
    (hc2 : M.toCombinatorialMap.rot.SameCycle x1 x2) (hcp : M.toCombinatorialMap.rot.SameCycle x1 p)
    (hp : M.tail p) (h1 : ¬ M.tail x1) (h1' : M.tail (M.toCombinatorialMap.rot⁻¹ x1))
    (h2 : ¬ M.tail x2) (h2' : M.tail (M.toCombinatorialMap.rot⁻¹ x2)) : x1 = x2 := by
  classical
  by_contra hne
  have hcard := (card_changes hB).2 x1 hs hk
  have hc2' : (M.toCombinatorialMap.rot⁻¹).SameCycle x1 x2 := by
    rw [Equiv.Perm.sameCycle_inv]; exact hc2
  have hcp' : (M.toCombinatorialMap.rot⁻¹).SameCycle p x1 := by
    rw [Equiv.Perm.sameCycle_inv]; exact hcp.symm
  obtain ⟨y3, hy3c, hy3⟩ := exists_tf (π := M.toCombinatorialMap.rot⁻¹) (b := M.tail) hp h1 hcp'
  have hy3c' : (M.toCombinatorialMap.rot⁻¹).SameCycle x1 y3 := by
    rw [Equiv.Perm.sameCycle_inv] at hy3c hcp' ⊢
    exact hcp.trans hy3c
  have hsub : ({x1, x2, y3} : Finset D) ⊆ changes M.toCombinatorialMap.rot⁻¹ M.tail x1 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_changes]
    rcases hy with rfl | rfl | rfl
    · exact ⟨Equiv.Perm.SameCycle.refl _ _, ⟨fun h => absurd h h1, fun h => absurd h1' h⟩⟩
    · exact ⟨hc2', ⟨fun h => absurd h h2, fun h => absurd h2' h⟩⟩
    · exact ⟨hy3c', ⟨fun h => hy3.2 |>.elim, fun _ => hy3.1⟩⟩
  have h13 : x1 ≠ y3 := fun h => h1 (h ▸ hy3.1)
  have h23 : x2 ≠ y3 := fun h => h2 (h ▸ hy3.1)
  have h3 : ({x1, x2, y3} : Finset D).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨x1, x2, y3, hne, h13, h23, rfl⟩
  have := Finset.card_le_card hsub
  omega

end FaceShape

end BipolarBusemann

end
