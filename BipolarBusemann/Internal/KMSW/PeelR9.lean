module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR8
public import BipolarBusemann.Internal.KMSW.PeelGlue
public import BipolarBusemann.Internal.KMSW.GluePresent

/-!
# `glue ∘ peel`: the dart bijection (packet K5c, part 9)

For a well-formed plan whose deleted edges are `remE` (`n` of them, `n = |remE|`), the glued map
`glue (mkMap h) _ t` has dart type `Kept ⊕ Fin (2 n)` (when `glueN = n`), and `keptEquiv` is the explicit
bijection with `D`: the `j`-th new dart is `remE[j/2]` (`j` even) or its reverse (`j` odd).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

namespace Plan

/-- The `j`-th new dart. -/
def rv (M : QMap D) (P : Plan D) (n : ℕ) (hn : n = P.remE.length) (j : Fin (2 * n)) : D :=
  if j.1 % 2 = 0 then P.remE[j.1 / 2]'(by have := j.2; omega)
  else M.B.toCombinatorialMap.edgeInv (P.remE[j.1 / 2]'(by have := j.2; omega))

theorem rv_even (n : ℕ) (hn : n = P.remE.length) (j : Fin (2 * n)) (hj : j.1 % 2 = 0) :
    rv M P n hn j = P.remE[j.1 / 2]'(by have := j.2; omega) := by
  simp [rv, hj]

theorem rv_odd (n : ℕ) (hn : n = P.remE.length) (j : Fin (2 * n)) (hj : j.1 % 2 = 1) :
    rv M P n hn j = M.B.toCombinatorialMap.edgeInv (P.remE[j.1 / 2]'(by have := j.2; omega)) := by
  simp [rv, hj]

theorem rv_rem (n : ℕ) (hn : n = P.remE.length) (j : Fin (2 * n)) : P.rem M (rv M P n hn j) := by
  unfold rv
  split_ifs with hj
  · exact Or.inl (List.getElem_mem _)
  · exact Or.inr (by rw [M.B.toCombinatorialMap.edgeInv_invol]; exact List.getElem_mem _)

theorem rv_injective (n : ℕ) (hn : n = P.remE.length)
    (hRn : (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).Nodup) :
    Function.Injective (rv M P n hn) := by
  have hnd := List.nodup_append.mp hRn
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  have hαinj : Function.Injective M.B.toCombinatorialMap.edgeInv := M.B.toCombinatorialMap.edgeInv.injective
  intro j j' hjj
  apply Fin.ext
  have hj1 := j.2
  have hj1' := j'.2
  rcases Nat.mod_two_eq_zero_or_one j.1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one j'.1 with h2 | h2
  · rw [rv_even n hn j h1, rv_even n hn j' h2] at hjj
    have := (List.Nodup.getElem_inj_iff hnd.1).mp hjj
    omega
  · rw [rv_even n hn j h1, rv_odd n hn j' h2] at hjj
    exact absurd rfl (hnd.2.2 _ (List.getElem_mem _) _ (List.mem_map.mpr ⟨_, List.getElem_mem _, hjj.symm⟩))
  · rw [rv_odd n hn j h1, rv_even n hn j' h2] at hjj
    exact absurd rfl (hnd.2.2 _ (List.getElem_mem _) _ (List.mem_map.mpr ⟨_, List.getElem_mem _, hjj⟩))
  · rw [rv_odd n hn j h1, rv_odd n hn j' h2] at hjj
    have := (List.Nodup.getElem_inj_iff hnd.1).mp (hαinj hjj)
    omega

theorem rv_surjective (n : ℕ) (hn : n = P.remE.length) {d : D} (hd : P.rem M d) :
    ∃ j, rv M P n hn j = d := by
  rcases hd with hd | hd
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    refine ⟨⟨2 * i, by omega⟩, ?_⟩
    rw [rv_even n hn _ (by simp)]
    simp
  · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hd
    refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
    rw [rv_odd n hn _ (by simp)]
    have : (2 * i + 1) / 2 = i := by omega
    simp only [this, hie, M.B.toCombinatorialMap.edgeInv_invol]

/-- **The bijection** `Kept ⊕ Fin (2 n) ≃ D`. -/
noncomputable def keptEquiv (n : ℕ) (hn : n = P.remE.length)
    (hRn : (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).Nodup) :
    P.Kept M ⊕ Fin (2 * n) ≃ D :=
  Equiv.ofBijective (Sum.elim Subtype.val (rv M P n hn)) (by
    refine ⟨?_, ?_⟩
    · rintro (x | j) (y | j') hxy
      · exact congrArg Sum.inl (Subtype.ext hxy)
      · exact absurd (by have h1 : x.1 = rv M P n hn j' := hxy; rw [h1]; exact rv_rem n hn j') x.2
      · exact absurd (by have h1 : rv M P n hn j = y.1 := hxy; rw [← h1]; exact rv_rem n hn j) y.2
      · exact congrArg Sum.inr (rv_injective n hn hRn hxy)
    · intro d
      by_cases hd : P.rem M d
      · obtain ⟨j, hj⟩ := rv_surjective n hn hd
        exact ⟨Sum.inr j, hj⟩
      · exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩)

@[simp] theorem keptEquiv_inl (n : ℕ) (hn : n = P.remE.length) (hRn) (d : P.Kept M) :
    keptEquiv (M := M) n hn hRn (Sum.inl d) = d.1 := rfl

@[simp] theorem keptEquiv_inr (n : ℕ) (hn : n = P.remE.length) (hRn) (j : Fin (2 * n)) :
    keptEquiv (M := M) n hn hRn (Sum.inr j) = rv M P n hn j := rfl

theorem rv_xor (n : ℕ) (hn : n = P.remE.length) (j : Fin (2 * n)) :
    rv M P n hn (KState.alphaPerm n j) = M.B.toCombinatorialMap.edgeInv (rv M P n hn j) := by
  rcases Nat.even_or_odd' j.1 with ⟨k, hk | hk⟩
  · have e1 : (KState.alphaPerm n j).1 = 2 * k + 1 := by rw [KState.alphaPerm_val, hk, KState.xor1_even]
    rw [rv_odd n hn _ (by rw [e1]; omega), rv_even n hn _ (by omega)]
    have : (KState.alphaPerm n j).1 / 2 = j.1 / 2 := by rw [e1]; omega
    simp only [this]
  · have e1 : (KState.alphaPerm n j).1 = 2 * k := by rw [KState.alphaPerm_val, hk, KState.xor1_odd]
    rw [rv_even n hn _ (by rw [e1]; omega), rv_odd n hn _ (by omega),
      M.B.toCombinatorialMap.edgeInv_invol]
    have : (KState.alphaPerm n j).1 / 2 = j.1 / 2 := by rw [e1]; omega
    simp only [this]

end Plan

end QMap

end BipolarBusemann

end
